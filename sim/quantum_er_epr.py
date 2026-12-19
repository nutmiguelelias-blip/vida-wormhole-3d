"""Simulación cuántica bilateral exacta: TFD (ER=EPR), No-Señalización, GJW y Schur.

Evalúa las predicciones selladas Q1..Q5 de PREDICCION-SELLADA.md en CPU (NumPy float64/complex128).
Sin hardware cuántico ni metáforas no verificadas.

Uso: python -B sim/quantum_er_epr.py
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
EVID = ROOT / "evidencia"
EVID.mkdir(parents=True, exist_ok=True)

I2 = np.eye(2, dtype=np.complex128)
X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
Y = np.array([[0, -1j], [1j, 0]], dtype=np.complex128)
Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)


def tfd_state(beta_delta: float) -> np.ndarray:
    """Estado |TFD(β)⟩ = (|00⟩ + e^{-βΔ/2}|11⟩) / sqrt(1 + e^{-βΔ})."""
    a = 1.0
    b = math.exp(-0.5 * beta_delta)
    norm = math.sqrt(a * a + b * b)
    psi = np.array([a / norm, 0.0, 0.0, b / norm], dtype=np.complex128)
    return psi


def partial_trace_L(rho: np.ndarray) -> np.ndarray:
    """Traza parcial sobre el subsistema L (primer qubit)."""
    t = rho.reshape(2, 2, 2, 2)
    return np.einsum("ijik->jk", t)


def von_neumann_entropy(rho: np.ndarray) -> float:
    eig = np.linalg.eigvalsh(0.5 * (rho + rho.conj().T))
    eig = eig[eig > 1e-15]
    return float(-np.sum(eig * np.log(eig)))


def random_su2(rng: np.random.Generator) -> np.ndarray:
    """Matriz aleatoria uniforme (Haar) en SU(2) mediante matriz gaussiana + QR."""
    g = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2))
    q, r = np.linalg.qr(g)
    d = np.diag(r)
    q = q * (d / np.abs(d))
    det = np.linalg.det(q)
    return q / np.sqrt(det)


def random_kraus_channel(rng: np.random.Generator, k_ops: int = 3) -> list[np.ndarray]:
    """Canal CPTP aleatorio en 1 qubit obtenido por descomposición polar de suma K†K."""
    raw = [rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)) for _ in range(k_ops)]
    S = sum(A.conj().T @ A for A in raw)
    vals, vecs = np.linalg.eigh(S)
    inv_sqrt = vecs @ np.diag(1.0 / np.sqrt(vals)) @ vecs.conj().T
    Ks = [A @ inv_sqrt for A in raw]
    # Verificar ∑ K†K = I
    err = np.linalg.norm(sum(K.conj().T @ K for K in Ks) - I2)
    assert err < 1e-13
    return Ks


def rx(theta: float) -> np.ndarray:
    return math.cos(0.5 * theta) * I2 - 1j * math.sin(0.5 * theta) * X


def exp_i_g_ZZ(g: float) -> np.ndarray:
    ZZ = np.kron(Z, Z)
    return math.cos(g) * np.eye(4, dtype=np.complex128) + 1j * math.sin(g) * ZZ


def main() -> None:
    rng = np.random.default_rng(20261219)
    delta = 1.0
    H1 = np.diag([0.0, delta]).astype(np.complex128)
    H_diff = np.kron(I2, H1) - np.kron(H1, I2)  # H_R - H_L
    H_sum = np.kron(I2, H1) + np.kron(H1, I2)   # H_R + H_L
    ZZ = np.kron(Z, Z)
    XX = np.kron(X, X)

    # Q1 & Q3: Barrido beta*delta en [0, 4] (21 puntos)
    betas = np.linspace(0.0, 4.0, 21)
    q1_rows = []
    max_global_err = 0.0
    max_reduced_err = 0.0
    min_entropy = 1e9
    max_hdiff_err = 0.0
    min_hsum_norm = 1e9
    max_zz_err = 0.0
    max_xx_err = 0.0

    for bd in betas:
        psi = tfd_state(float(bd))
        rho = np.outer(psi, psi.conj())
        rhoR = partial_trace_L(rho)
        pur_global = float(np.trace(rho @ rho).real)
        pur_R = float(np.trace(rhoR @ rhoR).real)
        e_b = math.exp(-float(bd))
        pur_R_exact = (1.0 + e_b * e_b) / ((1.0 + e_b) ** 2)
        S_R = von_neumann_entropy(rhoR)

        # H_R - H_L y H_R + H_L
        hdiff_norm = float(np.linalg.norm(H_diff @ psi))
        hsum_norm = float(np.linalg.norm(H_sum @ psi))
        zz_exp = float(np.vdot(psi, ZZ @ psi).real)
        xx_exp = float(np.vdot(psi, XX @ psi).real)
        xx_exact = 1.0 / math.cosh(0.5 * float(bd))

        max_global_err = max(max_global_err, abs(pur_global - 1.0))
        max_reduced_err = max(max_reduced_err, abs(pur_R - pur_R_exact))
        min_entropy = min(min_entropy, S_R)
        max_hdiff_err = max(max_hdiff_err, hdiff_norm)
        min_hsum_norm = min(min_hsum_norm, hsum_norm)
        max_zz_err = max(max_zz_err, abs(zz_exp - 1.0))
        max_xx_err = max(max_xx_err, abs(xx_exp - xx_exact))

        q1_rows.append({
            "beta_delta": float(bd),
            "purity_global": pur_global,
            "purity_R": pur_R,
            "purity_R_exact": pur_R_exact,
            "entropy_R_nats": S_R,
            "entropy_R_bits": S_R / math.log(2.0),
            "hdiff_norm": hdiff_norm,
            "hsum_norm": hsum_norm,
            "exp_ZZ": zz_exp,
            "exp_XX": xx_exp,
            "exp_XX_exact": xx_exact,
        })

    # Q2: No-Señalización (500 unitarias SU(2) + 50 canales CPTP de Kraus) en bd in {0, 1, 2}
    max_ns_unitary = 0.0
    max_ns_kraus = 0.0
    for bd in (0.0, 1.0, 2.0):
        psi = tfd_state(bd)
        rho = np.outer(psi, psi.conj())
        rhoR_0 = partial_trace_L(rho)
        for _ in range(500):
            UL = np.kron(random_su2(rng), I2)
            rhoR_1 = partial_trace_L(UL @ rho @ UL.conj().T)
            max_ns_unitary = max(max_ns_unitary, float(np.linalg.norm(rhoR_1 - rhoR_0, "fro")))
        for _ in range(50):
            Ks = random_kraus_channel(rng, k_ops=3)
            rho_k = sum(np.kron(K, I2) @ rho @ np.kron(K.conj().T, I2) for K in Ks)
            rhoR_k = partial_trace_L(rho_k)
            max_ns_kraus = max(max_ns_kraus, float(np.linalg.norm(rhoR_k - rhoR_0, "fro")))

    # Q4: Acoplamiento no-local tipo Gao-Jafferis-Wall: U_int = exp(i g Z_L Z_R)
    IY = np.kron(I2, Y)
    IX = np.kron(I2, X)
    gjw_rows = []
    q4_g0_max = 0.0
    q4_g_pi4_min = 1e9
    g_sweep = np.linspace(0.0, math.pi / 2, 33)
    gjw_curve = {}
    for bd in (0.0, 1.0, 2.0):
        psi = tfd_state(bd)
        R_L = np.kron(rx(math.pi / 2), I2)
        psi_pert = R_L @ psi
        vals = []
        for g in g_sweep:
            U = exp_i_g_ZZ(float(g))
            p0 = U @ psi
            p1 = U @ psi_pert
            y0 = float(np.vdot(p0, IY @ p0).real)
            y1 = float(np.vdot(p1, IY @ p1).real)
            x0 = float(np.vdot(p0, IX @ p0).real)
            x1 = float(np.vdot(p1, IX @ p1).real)
            vals.append({
                "g": float(g),
                "y_base": y0,
                "y_pert": y1,
                "delta_y": abs(y1 - y0),
                "x_base": x0,
                "x_pert": x1,
                "delta_x": abs(x1 - x0),
            })
        gjw_curve[f"bd_{int(bd)}"] = vals
        d0 = vals[0]["delta_y"]
        d_pi4 = vals[16]["delta_y"]  # g = pi/4 exactamente en índice 16 de 33
        if bd in (0.0, 1.0):
            q4_g0_max = max(q4_g0_max, d0)
            q4_g_pi4_min = min(q4_g_pi4_min, d_pi4)
        gjw_rows.append({
            "beta_delta": bd,
            "delta_y_g0": d0,
            "delta_y_g_pi4": d_pi4,
            "y_pert_g_pi4": vals[16]["y_pert"],
            "delta_x_g0": vals[0]["delta_x"],
            "delta_x_g_pi4": vals[16]["delta_x"],
            "x_pert_g_pi4": vals[16]["x_pert"],
            "sech_bd_half": 1.0 / math.cosh(0.5 * bd),
        })

    # Q5: Complemento de Schur / Información mutua gaussiana (covarianza 2x2)
    rho_vals = np.linspace(0.0, 0.99, 25)
    schur_rows = []
    max_schur_err = 0.0
    zero_only_at_0 = True
    for rv in rho_vals:
        r = float(rv)
        a, c = 2.3, 1.7
        b = r * math.sqrt(a * c)
        M = np.array([[a, b], [b, c]])
        detM = float(np.linalg.det(M))
        schur_c = c - (b * b) / a
        I_det = 0.5 * math.log((a * c) / detM)
        I_schur = -0.5 * math.log(schur_c / c)
        I_exact = -0.5 * math.log(1.0 - r * r)
        err = max(abs(I_det - I_exact), abs(I_schur - I_exact))
        max_schur_err = max(max_schur_err, err)
        if r == 0.0 and abs(I_det) > 1e-15:
            zero_only_at_0 = False
        if r > 0.0 and I_det <= 0.0:
            zero_only_at_0 = False
        schur_rows.append({"corr": r, "detM": detM, "schur_c": schur_c, "I_det": I_det, "I_exact": I_exact, "err": err})

    out = {
        "Q1": {
            "max_global_purity_err": max_global_err,
            "max_reduced_purity_err": max_reduced_err,
            "min_entropy_nats": min_entropy,
            "entropy_at_0_err": abs(q1_rows[0]["entropy_R_nats"] - math.log(2.0)),
            "rows": q1_rows,
            "pass": (max_global_err < 1e-14 and max_reduced_err < 1e-14 and min_entropy > 0.0
                     and abs(q1_rows[0]["entropy_R_nats"] - math.log(2.0)) < 1e-14),
        },
        "Q2": {
            "n_unitaries_per_beta": 500,
            "n_kraus_per_beta": 50,
            "max_diff_unitary_fro": max_ns_unitary,
            "max_diff_kraus_fro": max_ns_kraus,
            "pass": (max_ns_unitary < 1e-14 and max_ns_kraus < 1e-14),
        },
        "Q3": {
            "max_hdiff_norm": max_hdiff_err,
            "min_hsum_norm": min_hsum_norm,
            "max_zz_err": max_zz_err,
            "max_xx_err": max_xx_err,
            "pass": (max_hdiff_err < 1e-14 and min_hsum_norm > 0.1 and max_zz_err < 1e-14 and max_xx_err < 1e-14),
        },
        "Q4": {
            "max_delta_y_g0": q4_g0_max,
            "min_delta_y_g_pi4_bd01": q4_g_pi4_min,
            "summary": gjw_rows,
            "curves": gjw_curve,
            "pass": (q4_g0_max < 1e-14 and q4_g_pi4_min > 0.5),
        },
        "Q5": {
            "max_schur_err": max_schur_err,
            "zero_only_at_0": zero_only_at_0,
            "rows": schur_rows,
            "pass": (max_schur_err < 1e-14 and zero_only_at_0),
        },
    }
    (EVID / "quantum_er_epr.json").write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(json.dumps({k: v["pass"] for k, v in out.items()}, indent=2))
    print("Q1_max_err:", max_global_err, max_reduced_err)
    print("Q2_max_ns:", max_ns_unitary, max_ns_kraus)
    print("Q3_err:", max_hdiff_err, min_hsum_norm, max_zz_err, max_xx_err)
    print("Q4_gjw:", gjw_rows)
    print("Q5_schur_err:", max_schur_err)


if __name__ == "__main__":
    main()
