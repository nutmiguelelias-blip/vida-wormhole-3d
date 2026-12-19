# -*- coding: utf-8 -*-
"""
schur_page_sim.py — Caja B: curva de Page, Hayden-Preskill y complemento de Schur gaussiano.

Salida: salidas/mediciones.json (reproducible: semillas fijas, complex128/float64).
Entropías en bits (log2).
"""
import os

# Máximo 2 hilos (regla del encargo). Debe fijarse ANTES de importar numpy.
for var in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS",
            "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[var] = "2"

import json
import math
import platform
import sys
import time

import numpy as np
import scipy

AQUI = os.path.dirname(os.path.abspath(__file__))
SALIDAS = os.path.join(AQUI, "salidas")
os.makedirs(SALIDAS, exist_ok=True)

SEMILLA = 20261219


# ---------------------------------------------------------------------------
# Utilidades cuánticas
# ---------------------------------------------------------------------------
def estado_haar(dim, rng):
    """Estado puro aleatorio Haar: vector gaussiano complejo normalizado."""
    v = rng.normal(size=dim) + 1j * rng.normal(size=dim)
    v = v.astype(np.complex128)
    return v / np.linalg.norm(v)


def unitario_haar(dim, rng):
    """Unitario Haar vía QR de una matriz de Ginibre con corrección de fases (Mezzadri)."""
    z = (rng.normal(size=(dim, dim)) + 1j * rng.normal(size=(dim, dim))) / math.sqrt(2.0)
    q, r = np.linalg.qr(z.astype(np.complex128))
    fases = np.diag(r) / np.abs(np.diag(r))
    return q * fases[np.newaxis, :]


def entropia_bits_de_schmidt(psi, n_qubits, sub):
    """Entropía de von Neumann (bits) del subsistema `sub` (lista de índices de qubits)
    de un estado puro `psi` de `n_qubits` qubits, vía valores singulares (Schmidt)."""
    sub = list(sub)
    if len(sub) == 0 or len(sub) == n_qubits:
        return 0.0
    resto = [q for q in range(n_qubits) if q not in sub]
    t = psi.reshape([2] * n_qubits).transpose(sub + resto)
    m = t.reshape(2 ** len(sub), 2 ** len(resto))
    s = np.linalg.svd(m, compute_uv=False)
    p = s ** 2
    p = p[p > 1e-300]
    return float(-np.sum(p * np.log2(p)))


def page_bits(m, n):
    """Fórmula analítica finita de Page (m <= n): S = sum_{j=n+1}^{mn} 1/j - (m-1)/(2n), en bits."""
    if m > n:
        m, n = n, m
    if m == 1:
        return 0.0
    s = sum(1.0 / j for j in range(n + 1, m * n + 1)) - (m - 1) / (2.0 * n)
    return s / math.log(2.0)


# ---------------------------------------------------------------------------
# 1. Curva de Page (N = 8 qubits)
# ---------------------------------------------------------------------------
def curva_page(n=8, realizaciones=64, rng=None):
    S = np.zeros((realizaciones, n + 1))      # S(primeros k qubits) = radiación de k qubits
    Scomp = np.zeros((realizaciones, n + 1))  # S(últimos n-k qubits) = complemento exacto
    for r in range(realizaciones):
        psi = estado_haar(2 ** n, rng)
        for k in range(n + 1):
            S[r, k] = entropia_bits_de_schmidt(psi, n, list(range(k)))
            Scomp[r, k] = entropia_bits_de_schmidt(psi, n, list(range(k, n)))
    # (i) lectura literal de la curva: S(k) - S(8-k) con S(j) = entropía de los PRIMEROS j qubits
    simetria = np.max(np.abs(S - S[:, ::-1]), axis=1)  # por realización
    # (ii) identidad de estado puro: S(primeros k) - S(últimos 8-k)
    simetria_comp = np.max(np.abs(S - Scomp), axis=1)
    media = S.mean(axis=0)
    desv = S.std(axis=0, ddof=1)
    teoria = [page_bits(2 ** k, 2 ** (n - k)) for k in range(n + 1)]
    return {
        "N_qubits": n,
        "realizaciones": realizaciones,
        "dtype": "complex128",
        "k": list(range(n + 1)),
        "S_media_bits": media.tolist(),
        "S_desv_bits": desv.tolist(),
        "S_page_analitica_bits": teoria,
        "diferencia_media_menos_page_bits": (media - np.array(teoria)).tolist(),
        "max_abs_diferencia_vs_page_bits": float(np.max(np.abs(media - np.array(teoria)))),
        "simetria_max_por_realizacion_bits": simetria.tolist(),
        "simetria_max_global_bits": float(simetria.max()),
        "nota_simetria": "simetria_* compara S(primeros k) con S(primeros 8-k): subsistemas distintos, "
                         "simetría solo estadística. simetria_complemento_* compara S(primeros k) con "
                         "S(últimos 8-k) = complemento: identidad exacta de estado puro.",
        "simetria_complemento_max_por_realizacion_bits": simetria_comp.tolist(),
        "simetria_complemento_max_global_bits": float(simetria_comp.max()),
        "simetria_media_curva_max_bits": float(np.max(np.abs(media - media[::-1]))),
        "S0_S8_max_abs_bits": float(max(np.abs(S[:, 0]).max(), np.abs(S[:, n]).max())),
    }


# ---------------------------------------------------------------------------
# 2. Hayden-Preskill
# Qubits: 0 = R_ref, 1..4 = R_old, 5..9 = salida del unitario sobre (diario + BH).
# Diario (qubit 5 antes de U) en Bell con R_ref; BH (qubits 6..9) en Bell con R_old.
# R_new = primeros delta_k qubits de la salida (5 .. 5+delta_k-1).
# ---------------------------------------------------------------------------
def estado_inicial_hp():
    n = 10
    psi = np.zeros([2] * n, dtype=np.complex128)
    # |Phi+>_{ref,diario} ⊗ prod_j |Phi+>_{old_j, bh_j}
    for bits in range(2 ** 5):
        ref = (bits >> 4) & 1
        old = [(bits >> (3 - j)) & 1 for j in range(4)]
        idx = [ref] + old + [ref] + old  # diario = ref, bh_j = old_j
        psi[tuple(idx)] = 1.0
    psi = psi.reshape(-1)
    return psi / np.linalg.norm(psi)


def hayden_preskill(unitarios=64, rng=None):
    psi0 = estado_inicial_hp()
    deltas = list(range(6))
    I = np.zeros((unitarios, len(deltas)))
    for u in range(unitarios):
        U = unitario_haar(32, rng)
        # aplicar U sobre los 5 últimos qubits (índices 5..9)
        m = psi0.reshape(2 ** 5, 2 ** 5)  # (ref+old) x (diario+bh)
        psi = (m @ U.T).reshape(-1)
        for d in deltas:
            A = [0]
            B = [1, 2, 3, 4] + [5 + j for j in range(d)]
            sA = entropia_bits_de_schmidt(psi, 10, A)
            sB = entropia_bits_de_schmidt(psi, 10, B)
            sAB = entropia_bits_de_schmidt(psi, 10, A + B)
            I[u, d] = sA + sB - sAB
    difs = np.diff(I, axis=1)
    # Control sin radiación antigua: I(R_ref ; R_new) (no requerido, referencia)
    return {
        "dtype": "complex128",
        "unitarios_haar": unitarios,
        "qubits": {"R_ref": 1, "diario": 1, "BH": 4, "R_old": 4, "U_actua_sobre": 5},
        "I_inicial_ref_diario_bits": 2.0,
        "delta_k": deltas,
        "I_media_bits": I.mean(axis=0).tolist(),
        "I_desv_bits": I.std(axis=0, ddof=1).tolist(),
        "I_min_bits": I.min(axis=0).tolist(),
        "I_max_bits": I.max(axis=0).tolist(),
        "max_abs_I_delta0_bits": float(np.abs(I[:, 0]).max()),
        "max_abs_I_delta5_menos_2_bits": float(np.abs(I[:, 5] - 2.0).max()),
        "min_incremento_por_paso_bits": float(difs.min()),
        "monotona_todas_realizaciones_tol_1e-10": bool(difs.min() >= -1e-10),
    }


# ---------------------------------------------------------------------------
# 3. Cadena armónica gaussiana: Schur vs autovalores simplécticos
# H = 1/2 sum p_i^2 + 1/2 q^T K q,  K = w0^2 I + kappa * Laplaciano (extremos libres)
# Estado fundamental (hbar = 1): <qq> = K^{-1/2}/2, <pp> = K^{1/2}/2, <qp>_sim = 0.
# Orden por modo: (q_1, p_1, q_2, p_2, ...). Vacío desacoplado: Sigma = I/2.
# ---------------------------------------------------------------------------
def raiz_simetrica(K, signo):
    w, V = np.linalg.eigh(K)
    return (V * (w ** (0.5 * signo))) @ V.T


def omega_simplectica(n):
    return np.kron(np.eye(n), np.array([[0.0, 1.0], [-1.0, 0.0]]))


def autovalores_simplecticos(S):
    n = S.shape[0] // 2
    ev = np.linalg.eigvals(1j * omega_simplectica(n) @ S)
    return np.sort(np.abs(ev.real))[::2]  # vienen en pares ±nu


def entropia_gaussiana_bits(nus):
    s = 0.0
    for nu in nus:
        a, b = nu + 0.5, nu - 0.5
        s += a * math.log2(a)
        if b > 1e-15:
            s -= b * math.log2(b)
    return s


def cadena_schur(M, w0=1.0, kappa=1.0):
    lap = np.zeros((M, M))
    for i in range(M - 1):
        lap[i, i] += 1; lap[i + 1, i + 1] += 1
        lap[i, i + 1] -= 1; lap[i + 1, i] -= 1
    K = w0 ** 2 * np.eye(M) + kappa * lap
    X = 0.5 * raiz_simetrica(K, -1)
    P = 0.5 * raiz_simetrica(K, +1)
    Sigma = np.zeros((2 * M, 2 * M))
    Sigma[0::2, 0::2] = X
    Sigma[1::2, 1::2] = P
    h = M // 2
    iL = np.arange(0, 2 * h)
    iR = np.arange(2 * h, 2 * M)
    SL = Sigma[np.ix_(iL, iL)]
    SR = Sigma[np.ix_(iR, iR)]
    SRL = Sigma[np.ix_(iR, iL)]
    SLR = Sigma[np.ix_(iL, iR)]
    schur = SR - SRL @ np.linalg.solve(SL, SLR)
    det_total = np.linalg.det(Sigma)
    det_schur = np.linalg.det(SL) * np.linalg.det(schur)
    err_rel = abs(det_total - det_schur) / abs(det_total)
    # también en log para evitar problemas de escala
    _, ld_tot = np.linalg.slogdet(Sigma)
    _, ld_L = np.linalg.slogdet(SL)
    _, ld_S = np.linalg.slogdet(schur)
    nus_tot = autovalores_simplecticos(Sigma)
    nus_R = autovalores_simplecticos(SR)
    nus_L = autovalores_simplecticos(SL)
    S_R = entropia_gaussiana_bits(nus_R)
    S_L = entropia_gaussiana_bits(nus_L)
    return {
        "M_modes": M,
        "w0": w0, "kappa": kappa,
        "det_Sigma": float(det_total),
        "det_Sigma_esperado_4^-M": 4.0 ** (-M),
        "err_rel_det_vs_4^-M": float(abs(det_total - 4.0 ** (-M)) / 4.0 ** (-M)),
        "det_SigmaL_por_det_Schur": float(det_schur),
        "err_rel_identidad_schur": float(err_rel),
        "err_abs_logdet_schur": float(abs(ld_tot - ld_L - ld_S)),
        "max_abs_nu_total_menos_medio": float(np.max(np.abs(nus_tot - 0.5))),
        "min_nu_R": float(nus_R.min()),
        "nu_R": nus_R.tolist(),
        "S_R_bits": S_R,
        "S_L_bits": S_L,
        "abs_S_L_menos_S_R_bits": abs(S_L - S_R),
        # reducción de varianza condicional: det(Schur) <= det(Sigma_R)
        "det_Sigma_R": float(np.linalg.det(SR)),
        "det_Schur_R_dado_L": float(np.linalg.det(schur)),
    }


def main():
    t0 = time.time()
    rng = np.random.default_rng(SEMILLA)
    page = curva_page(8, 64, rng)
    hp = hayden_preskill(64, rng)
    schur = [cadena_schur(M) for M in (4, 8, 16, 32)]
    res = {
        "semilla": SEMILLA,
        "entorno": {"python": sys.version.split()[0], "numpy": np.__version__,
                    "scipy": scipy.__version__, "plataforma": platform.platform(),
                    "hilos": 2},
        "unidades_entropia": "bits",
        "page": page,
        "hayden_preskill": hp,
        "schur_gaussiano": {
            "casos": schur,
            "max_err_rel_identidad_schur": max(c["err_rel_identidad_schur"] for c in schur),
            "max_abs_nu_total_menos_medio": max(c["max_abs_nu_total_menos_medio"] for c in schur),
            "S_R_bits_por_M": {str(c["M_modes"]): c["S_R_bits"] for c in schur},
        },
        "segundos": round(time.time() - t0, 3),
    }
    with open(os.path.join(SALIDAS, "mediciones.json"), "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2, ensure_ascii=False)
    # Resumen en pantalla
    print("PAGE media:", np.round(page["S_media_bits"], 4))
    print("PAGE teor :", np.round(page["S_page_analitica_bits"], 4))
    print("PAGE simetria literal max:", page["simetria_max_global_bits"], " complemento max:", page["simetria_complemento_max_global_bits"], " max|dif|:", page["max_abs_diferencia_vs_page_bits"])
    print("HP I media:", np.round(hp["I_media_bits"], 4), " min:", np.round(hp["I_min_bits"], 4))
    print("HP d0:", hp["max_abs_I_delta0_bits"], " d5-2:", hp["max_abs_I_delta5_menos_2_bits"], " monotona:", hp["monotona_todas_realizaciones_tol_1e-10"])
    for c in schur:
        print("M=%2d errSchur=%.2e logerr=%.2e |nu-1/2|=%.2e minnuR=%.6f S_R=%.5f det/4^-M err=%.2e" % (
            c["M_modes"], c["err_rel_identidad_schur"], c["err_abs_logdet_schur"],
            c["max_abs_nu_total_menos_medio"], c["min_nu_R"], c["S_R_bits"], c["err_rel_det_vs_4^-M"]))
    print("segundos:", res["segundos"])


if __name__ == "__main__":
    main()
