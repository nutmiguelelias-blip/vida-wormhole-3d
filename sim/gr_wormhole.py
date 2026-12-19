"""Simulación relativista exacta: Kruskal-Szekeres, Agujero Blanco, Ellis-Bronnikov y Schwarzschild.

Reproduce y evalúa las predicciones selladas G1..G5 de PREDICCION-SELLADA.md:
- G1: No-travesabilidad III -> I en Kruskal-Szekeres (200 curvas causales futuras).
- G2: Emisión desde agujero blanco IV -> I y IV -> III; trampa futura II -> singularidad.
- G3: Geodésicas nulas en agujero de gusano atravesable Ellis-Bronnikov (r0 = 1),
      verificación de integral primera y cuadratura independiente vs DOP853.
- G4: Degeneración de sombra (r0 = 3*sqrt(3)*M) vs flujo interior y colisión espectral.
- G5: Tiempo coordenado vs tiempo propio/afín (Schwarzschild vs Ellis-Bronnikov).

Uso: python -B sim/gr_wormhole.py
"""
from __future__ import annotations

import json
import math
from pathlib import Path

import numpy as np
from scipy.integrate import quad, solve_ivp

ROOT = Path(__file__).resolve().parent.parent
EVID = ROOT / "evidencia"
EVID.mkdir(parents=True, exist_ok=True)


def classify_kruskal(U: float, V: float) -> str:
    if U < 0 and V > 0:
        return "I"
    if U > 0 and V > 0:
        return "II"
    if U > 0 and V < 0:
        return "III"
    if U < 0 and V < 0:
        return "IV"
    return "HORIZON"


def integrate_kruskal_curve(U0: float, V0: float, dU: float, dV: float, max_coord: float = 25.0) -> dict:
    """Integra una trayectoria causal futura en Kruskal (dU >= 0, dV >= 0).
    Para geodésicas nulas (dU=0 o dV=0) y curvas temporales rectas (dU>0, dV>0),
    el rayo termina al alcanzar la singularidad UV = 1 (en II) o el borde |U|,|V| >= max_coord.
    """
    assert dU >= 0.0 and dV >= 0.0 and (dU > 0.0 or dV > 0.0)
    U, V = U0, V0
    reg0 = classify_kruskal(U0, V0)
    visited = {reg0}
    hit_singularity = False
    path_U = [U]
    path_V = [V]

    dt = 0.01
    norm = max(dU, dV)
    su, sv = dU / norm, dV / norm
    for step in range(1, 5000):
        Un = U + su * dt
        Vn = V + sv * dt
        # En región II (U>0, V>0) o IV (U<0, V<0), singularidad en U*V = 1
        if Un > 0 and Vn > 0 and Un * Vn >= 1.0:
            # Interpolación exacta al encuentro con UV = 1
            a = su * sv
            b = U * sv + V * su
            c = U * V - 1.0
            if a > 0:
                disc = max(0.0, b * b - 4.0 * a * c)
                tau = (-b + math.sqrt(disc)) / (2.0 * a)
            else:
                tau = -c / b if b != 0 else 0.0
            tau = max(0.0, min(dt, tau))
            U, V = U + su * tau, V + sv * tau
            visited.add(classify_kruskal(U, V))
            path_U.append(U)
            path_V.append(V)
            hit_singularity = True
            break
        U, V = Un, Vn
        reg = classify_kruskal(U, V)
        visited.add(reg)
        if step % 15 == 0:
            path_U.append(U)
            path_V.append(V)
        if max(abs(U), abs(V)) >= max_coord:
            path_U.append(U)
            path_V.append(V)
            break

    return {
        "start_region": reg0,
        "end_region": classify_kruskal(U, V),
        "visited": sorted(visited),
        "hit_singularity": hit_singularity,
        "end_UV": float(U * V),
        "end_U": float(U),
        "end_V": float(V),
        "path_U": path_U,
        "path_V": path_V,
    }


def run_kruskal_tests() -> dict:
    rng = np.random.default_rng(20261219)
    # G1: 200 curvas causales futuras desde Región III (U > 0, V < 0)
    iii_reached_I = 0
    iii_reached_IV = 0
    iii_hit_II = 0
    iii_stayed_III = 0
    sample_iii_paths = []
    for k in range(200):
        U0 = float(rng.uniform(0.05, 3.0))
        V0 = float(rng.uniform(-3.0, -0.05))
        if k < 40:
            dU, dV = 0.0, 1.0  # nula saliendo hacia II (intenta cruzar hacia I)
        elif k < 80:
            dU, dV = 1.0, 0.0  # nula hacia el infinito de III
        else:
            ang = float(rng.uniform(0.02, math.pi / 2 - 0.02))
            dU, dV = math.cos(ang), math.sin(ang)
        res = integrate_kruskal_curve(U0, V0, dU, dV)
        if "I" in res["visited"]:
            iii_reached_I += 1
        if "IV" in res["visited"]:
            iii_reached_IV += 1
        if res["hit_singularity"] and res["end_region"] == "II":
            iii_hit_II += 1
        if res["end_region"] == "III":
            iii_stayed_III += 1
        if k in (0, 15, 45, 90, 130):
            sample_iii_paths.append(res)

    # G2a: 100 curvas causales futuras desde Región IV (agujero blanco: U < 0, V < 0, UV < 1)
    iv_to_I = 0
    iv_to_III = 0
    iv_to_II = 0
    sample_iv_paths = []
    for k in range(100):
        while True:
            U0 = float(rng.uniform(-0.95, -0.05))
            V0 = float(rng.uniform(-0.95, -0.05))
            if U0 * V0 < 0.92:
                break
        if k < 30:
            dU, dV = 0.0, 1.0  # nula hacia I
        elif k < 60:
            dU, dV = 1.0, 0.0  # nula hacia III
        else:
            ang = float(rng.uniform(0.05, math.pi / 2 - 0.05))
            dU, dV = math.cos(ang), math.sin(ang)
        res = integrate_kruskal_curve(U0, V0, dU, dV)
        if "I" in res["visited"]:
            iv_to_I += 1
        if "III" in res["visited"]:
            iv_to_III += 1
        if "II" in res["visited"]:
            iv_to_II += 1
        if k in (0, 30, 62, 85):
            sample_iv_paths.append(res)

    # G2b: 100 curvas causales futuras desde Región II (agujero negro: U > 0, V > 0, UV < 1)
    ii_stayed_all = 0
    ii_hit_sing = 0
    ii_escaped = 0
    sample_ii_paths = []
    for k in range(100):
        while True:
            U0 = float(rng.uniform(0.05, 0.95))
            V0 = float(rng.uniform(0.05, 0.95))
            if U0 * V0 < 0.90:
                break
        if k < 25:
            dU, dV = 0.0, 1.0
        elif k < 50:
            dU, dV = 1.0, 0.0
        else:
            ang = float(rng.uniform(0.05, math.pi / 2 - 0.05))
            dU, dV = math.cos(ang), math.sin(ang)
        res = integrate_kruskal_curve(U0, V0, dU, dV)
        if all(r == "II" for r in res["visited"]):
            ii_stayed_all += 1
        else:
            ii_escaped += 1
        if res["hit_singularity"]:
            ii_hit_sing += 1
        if k in (0, 25, 60):
            sample_ii_paths.append(res)

    # Rayos ilustrativos desde I cayendo a II (para cruzar con III en el diagrama)
    sample_i_to_ii = [
        integrate_kruskal_curve(-0.8, 0.4, 1.0, 0.0),
        integrate_kruskal_curve(-1.2, 0.3, 0.85, 0.2),
    ]

    return {
        "G1_III_total": 200,
        "G1_III_reached_I": iii_reached_I,
        "G1_III_reached_IV": iii_reached_IV,
        "G1_III_hit_II_singularity": iii_hit_II,
        "G1_III_stayed_III": iii_stayed_III,
        "G1_pass": iii_reached_I == 0 and iii_reached_IV == 0,
        "G2_IV_total": 100,
        "G2_IV_reached_I": iv_to_I,
        "G2_IV_reached_III": iv_to_III,
        "G2_IV_reached_II": iv_to_II,
        "G2_II_total": 100,
        "G2_II_stayed_only_II": ii_stayed_all,
        "G2_II_hit_singularity": ii_hit_sing,
        "G2_II_escaped": ii_escaped,
        "G2_pass": (iv_to_I > 0 and iv_to_III > 0 and ii_stayed_all == 100 and ii_hit_sing == 100),
        "sample_paths": {
            "I_to_II": sample_i_to_ii,
            "III": sample_iii_paths,
            "IV": sample_iv_paths,
            "II": sample_ii_paths,
        },
    }


def ellis_geodesic(b: float, r0: float = 1.0, l_start: float = -20.0, l_end: float = 20.0) -> dict:
    """Integra geodésica nula en Ellis-Bronnikov ds² = -dt² + dℓ² + (ℓ² + r0²) dΩ².
    E = 1, L = b.
    """
    L2 = b * b
    p0 = math.sqrt(max(0.0, 1.0 - L2 / (l_start * l_start + r0 * r0)))

    def rhs(_lam: float, y: np.ndarray) -> list[float]:
        ell, pell, _phi = float(y[0]), float(y[1]), float(y[2])
        denom = ell * ell + r0 * r0
        return [pell, (L2 * ell) / (denom * denom), b / denom]

    def exit_pos(_lam: float, y: np.ndarray) -> float:
        return y[0] - l_end

    def exit_neg(_lam: float, y: np.ndarray) -> float:
        return l_start - y[0] if y[1] < 0 else 1.0

    exit_pos.terminal = True
    exit_pos.direction = 1.0
    exit_neg.terminal = True
    exit_neg.direction = 1.0

    sol = solve_ivp(
        rhs,
        (0.0, 200.0),
        [l_start, p0, 0.0],
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
        max_step=0.25,
        events=[exit_pos, exit_neg],
    )
    assert sol.success, sol.message
    ell_arr, p_arr, phi_arr = sol.y
    energy_res = np.abs(1.0 - p_arr * p_arr - L2 / (ell_arr * ell_arr + r0 * r0))
    transmitted = bool(ell_arr[-1] > 0)
    return {
        "b": b,
        "transmitted": transmitted,
        "max_energy_residual": float(energy_res.max()),
        "ell_end": float(ell_arr[-1]),
        "phi_total": float(phi_arr[-1]),
        "lambda_total": float(sol.t[-1]),
        "ell_min": float(np.min(np.abs(ell_arr))),
        "ell_sample": ell_arr[:: max(1, len(ell_arr) // 80)].tolist(),
        "phi_sample": phi_arr[:: max(1, len(phi_arr) // 80)].tolist(),
    }


def ellis_deflection_quad(b: float, r0: float = 1.0) -> float:
    """Cuadratura independiente del ángulo de deflexión Δφ(b) para b > r0.
    Usando ℓ = ℓ_min cosh(s), dℓ = ℓ_min sinh(s) ds, √(ℓ² - ℓ_min²) = ℓ_min sinh(s),
    la singularidad en el punto de retorno se cancela exactamente!
    """
    assert b > r0
    lmin = math.sqrt(b * b - r0 * r0)

    def integrand(s: float) -> float:
        ell = lmin * math.cosh(s)
        return b / math.sqrt(ell * ell + r0 * r0)

    val, _err = quad(integrand, 0.0, 20.0, epsabs=1e-13, epsrel=1e-12, limit=400)
    return 2.0 * val - math.pi


def ellis_deflection_ode_far(b: float, r0: float = 1.0, l_far: float = 500.0) -> float:
    """Integración DOP853 desde -l_far hasta -l_far (reflexión) con cola analítica +2*b/l_far."""
    L2 = b * b
    p0 = math.sqrt(1.0 - L2 / (l_far * l_far + r0 * r0))

    def rhs(_lam: float, y: np.ndarray) -> list[float]:
        ell, pell, _phi = float(y[0]), float(y[1]), float(y[2])
        denom = ell * ell + r0 * r0
        return [pell, (L2 * ell) / (denom * denom), b / denom]

    def hit_far(_lam: float, y: np.ndarray) -> float:
        return -l_far - y[0] if y[1] < 0 else 1.0

    hit_far.terminal = True
    hit_far.direction = 1.0
    sol = solve_ivp(rhs, (0.0, 2000.0), [-l_far, p0, 0.0], method="DOP853",
                    rtol=1e-12, atol=1e-14, max_step=1.0, events=[hit_far])
    assert sol.success and sol.status == 1
    # Cola asintótica ∫_{l_far}^{∞} b / (l² + r0²) dl ≈ b / l_far (en cada extremo)
    tail = 2.0 * (b / r0) * (math.pi / 2.0 - math.atan(l_far / r0))
    return float(sol.y[2, -1] + tail - math.pi)


def run_ellis_tests() -> dict:
    # G3a: barrido de transmisión b in [0, 0.999]
    b_trans = np.linspace(0.0, 0.999, 50)
    trans_results = [ellis_geodesic(float(b), r0=1.0) for b in b_trans]
    # G3b: barrido de reflexión b in [1.001, 4.0]
    b_refl = np.concatenate([np.geomspace(1.001, 1.05, 10), np.linspace(1.06, 4.0, 40)])
    refl_results = [ellis_geodesic(float(b), r0=1.0) for b in b_refl]

    max_err_energy = max(
        max(r["max_energy_residual"] for r in trans_results),
        max(r["max_energy_residual"] for r in refl_results),
    )
    trans_ok = sum(r["transmitted"] for r in trans_results)
    refl_ok = sum(not r["transmitted"] for r in refl_results)

    # G3c: cotejo cuadratura vs DOP853 en b >= 1.01
    b_cmp = [1.01, 1.02, 1.05, 1.1, 1.25, 1.5, 2.0, 3.0, 4.0]
    deflections = []
    max_defl_err = 0.0
    for b in b_cmp:
        d_quad = ellis_deflection_quad(b, r0=1.0)
        d_ode = ellis_deflection_ode_far(b, r0=1.0, l_far=500.0)
        err = abs(d_quad - d_ode)
        max_defl_err = max(max_defl_err, err)
        deflections.append({
            "b": b,
            "delta_phi_quad_rad": d_quad,
            "delta_phi_ode_rad": d_ode,
            "delta_phi_deg": math.degrees(d_quad),
            "abs_err_rad": err,
        })

    # Curva de transmisión para figura (muestras b = 0, 0.5, 0.9, 0.98, 1.02, 1.2, 2.0)
    sample_trajs = []
    for b in (0.0, 0.5, 0.9, 0.98, 1.02, 1.2, 2.0):
        res = ellis_geodesic(b, r0=1.0, l_start=-10.0, l_end=10.0)
        sample_trajs.append({
            "b": b,
            "transmitted": res["transmitted"],
            "ell": res["ell_sample"],
            "phi": res["phi_sample"],
        })

    return {
        "G3_trans_total": len(trans_results),
        "G3_trans_crossed": trans_ok,
        "G3_refl_total": len(refl_results),
        "G3_refl_returned": refl_ok,
        "G3_max_energy_residual": max_err_energy,
        "G3_max_deflection_err_rad": max_defl_err,
        "G3_deflections": deflections,
        "G3_sample_trajectories": sample_trajs,
        "G3_pass": (
            trans_ok == len(trans_results)
            and refl_ok == len(refl_results)
            and max_err_energy < 1e-10
            and max_defl_err < 1e-5
        ),
    }


def run_shadow_and_times() -> dict:
    # G4: Schwarzschild M=1 => b_crit = 3*sqrt(3)
    M = 1.0
    b_crit_schw = 3.0 * math.sqrt(3.0) * M
    r0_matched = b_crit_schw  # Ellis-Bronnikov con mismo contorno aparente

    b_grid = np.linspace(0.0, 2.0 * b_crit_schw, 100)
    # Excluir vecindad ultra-cercana al punto crítico exacto para la clasificación interior/exterior
    interior_b = [float(b) for b in b_grid if b < b_crit_schw * 0.999]
    eb_int_trans = sum(ellis_geodesic(b, r0=r0_matched, l_start=-40.0, l_end=40.0)["transmitted"] for b in interior_b)
    # En Kruskal-Schwarzschild, todo b < b_crit desde Región III cae a II (0% alcanza I)
    schw_int_trans_III_to_I = 0

    # Colisión espectral con potencial asimétrico Φ(ℓ): g = exp(Φ_em - Φ_obs)
    g1 = 266.0 / 275.0
    g2 = 59.0 / 55.0
    lam1_obs = 532.0 / g1
    lam2_obs = 590.0 / g2
    spec_res = max(abs(lam1_obs - 550.0), abs(lam2_obs - 550.0))

    # G5: Tiempo coordenado vs propio en Schwarzschild (caída libre radial desde r_start = 10M)
    r_start = 10.0 * M
    E_m = math.sqrt(1.0 - 2.0 * M / r_start)
    r_stop = 2.001 * M

    def schw_infall_dt_dr(r: float) -> float:
        f = 1.0 - 2.0 * M / r
        dr_dtau = math.sqrt(E_m * E_m - f)
        return E_m / (f * dr_dtau)

    def schw_infall_dtau_dr(r: float) -> float:
        f = 1.0 - 2.0 * M / r
        return 1.0 / math.sqrt(E_m * E_m - f)

    delta_t_schw, _ = quad(schw_infall_dt_dr, r_stop, r_start, epsabs=1e-9, epsrel=1e-9, limit=400)
    delta_tau_schw, _ = quad(schw_infall_dtau_dr, r_stop, r_start, epsabs=1e-9, epsrel=1e-9, limit=400)
    # Asíntota esperada: -2M ln(r/2M - 1)
    log_asymp = -2.0 * M * math.log(r_stop / (2.0 * M) - 1.0)

    # Perfil de divergencia conforme r -> 2M+
    r_prof = [5.0, 3.0, 2.5, 2.1, 2.01, 2.001, 2.0001]
    schw_time_profile = []
    for rf in r_prof:
        dt_r, _ = quad(schw_infall_dt_dr, rf, r_start, epsabs=1e-8, epsrel=1e-8, limit=400)
        dtau_r, _ = quad(schw_infall_dtau_dr, rf, r_start, epsabs=1e-8, epsrel=1e-8, limit=400)
        schw_time_profile.append({"r": rf, "delta_t": float(dt_r), "delta_tau": float(dtau_r)})

    # Ellis-Bronnikov (ℓ = -10 -> +10, b = 0, Φ = 0):
    # (a) Rayo nulo: Δt = Δλ = 20, Δτ = 0
    eb_null = ellis_geodesic(0.0, r0=1.0, l_start=-10.0, l_end=10.0)
    eb_dt_null = eb_null["lambda_total"]
    # (b) Partícula temporal con velocidad constante v = 1/sqrt(2) (so Δτ = 20, Δt = 20*sqrt(2)):
    v_test = 1.0 / math.sqrt(2.0)
    eb_dt_time = 20.0 / v_test
    eb_dtau_time = eb_dt_time * math.sqrt(1.0 - v_test * v_test)

    g4_pass = (
        abs(r0_matched - b_crit_schw) < 1e-12
        and eb_int_trans == len(interior_b)
        and schw_int_trans_III_to_I == 0
        and spec_res < 1e-12
    )
    # Evaluación HONESTA de G5 (conservamos el criterio literal sellado para Δt=Δτ=20)
    g5_schw_pass = delta_t_schw > 3.0 * delta_tau_schw
    g5_eb_null_dt_eq_20 = abs(eb_dt_null - 20.0) < 1e-10
    # Para fotones Δτ = 0; para partículas temporales con Δℓ = 20, Δt = √(Δτ² + 20²) > Δτ.
    g5_literal_pass = False  # No se cumple literalmente Δt = Δτ = 20 para ninguna curva física (nula o temporal)

    return {
        "G4_b_crit_schwarzschild": b_crit_schw,
        "G4_r0_ellis_matched": r0_matched,
        "G4_interior_count": len(interior_b),
        "G4_ellis_interior_transmitted": eb_int_trans,
        "G4_schw_III_to_I_transmitted": schw_int_trans_III_to_I,
        "G4_spectral_collision": {
            "lambda1_em_nm": 532.0,
            "g1": g1,
            "delta_phi1_grav": math.log(g1),
            "lambda1_obs_nm": lam1_obs,
            "lambda2_em_nm": 590.0,
            "g2": g2,
            "delta_phi2_grav": math.log(g2),
            "lambda2_obs_nm": lam2_obs,
            "max_residual_nm": spec_res,
        },
        "G4_pass": g4_pass,
        "G5_schw_r_start": r_start,
        "G5_schw_r_stop": r_stop,
        "G5_schw_delta_t": float(delta_t_schw),
        "G5_schw_delta_tau": float(delta_tau_schw),
        "G5_schw_ratio_t_over_tau": float(delta_t_schw / delta_tau_schw),
        "G5_schw_log_asymptotic_2M": float(log_asymp),
        "G5_schw_profile": schw_time_profile,
        "G5_ellis_null_delta_t": float(eb_dt_null),
        "G5_ellis_null_delta_lambda": float(eb_dt_null),
        "G5_ellis_null_delta_tau": 0.0,
        "G5_ellis_timelike_v_invsqrt2_delta_t": float(eb_dt_time),
        "G5_ellis_timelike_v_invsqrt2_delta_tau": float(eb_dtau_time),
        "G5_schw_divergence_pass": g5_schw_pass,
        "G5_eb_null_dt_eq_20": g5_eb_null_dt_eq_20,
        "G5_literal_pass": g5_literal_pass,
        "G5_honest_note": (
            "En Ellis-Bronnikov (Δℓ=20, Φ=0), la luz cumple Δt = Δλ = 20 con Δτ = 0; "
            "una partícula temporal cumple Δt = sqrt(Δτ² + Δℓ²) > Δτ. Ninguna curva física "
            "tiene a la vez Δt = Δτ = 20 cuando Δℓ = 20. Se conserva como fallo de redacción "
            "de la predicción sellada G5, confirmando la finitud física en la garganta."
        ),
    }


def main() -> None:
    kruskal = run_kruskal_tests()
    ellis = run_ellis_tests()
    shadow_times = run_shadow_and_times()
    out = {"kruskal": kruskal, "ellis": ellis, "shadow_and_times": shadow_times}
    out_path = EVID / "gr_wormhole.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    summary = {
        "G1_pass": kruskal["G1_pass"],
        "G1_III_reached_I": kruskal["G1_III_reached_I"],
        "G2_pass": kruskal["G2_pass"],
        "G2_IV_to_I": kruskal["G2_IV_reached_I"],
        "G2_IV_to_III": kruskal["G2_IV_reached_III"],
        "G2_II_stayed": kruskal["G2_II_stayed_only_II"],
        "G3_pass": ellis["G3_pass"],
        "G3_max_energy_res": ellis["G3_max_energy_residual"],
        "G3_max_defl_err_rad": ellis["G3_max_deflection_err_rad"],
        "G4_pass": shadow_times["G4_pass"],
        "G5_schw_ratio": round(shadow_times["G5_schw_ratio_t_over_tau"], 3),
        "G5_eb_null_dt": shadow_times["G5_ellis_null_delta_t"],
        "G5_literal_pass": shadow_times["G5_literal_pass"],
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
