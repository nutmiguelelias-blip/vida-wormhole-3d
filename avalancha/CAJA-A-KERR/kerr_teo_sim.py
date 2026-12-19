# -*- coding: utf-8 -*-
"""
Simulación Caja A: Kerr ecuatorial vs garganta rotante de Teo (M = 1, float64).

Convención del encargo (pantalla del observador):
  b_minus < 0  -> órbita fotónica PRÓGRADA  (r_ph_minus, |b| pequeño)
  b_plus  > 0  -> órbita fotónica RETRÓGRADA (r_ph_plus,  |b| grande)
  D = b_plus - b_minus ;  delta_x = (b_plus + b_minus)/2
Internamente, b_fis = L/E con signo físico (prógrado b_fis > 0), y b_pantalla = -b_fis.
"""
import os
# Máximo 2 hilos (regla del encargo) ANTES de importar numpy
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[v] = "2"

import json, math, platform, sys, hashlib
import numpy as np
import scipy
from scipy.optimize import brentq, minimize_scalar

M = 1.0
SPINS = [0.0, 0.3, 0.5, 0.8, 0.94, 0.99]
D0 = 6.0 * math.sqrt(3.0)
XTOL = 1e-15
RTOL = 4 * np.finfo(float).eps


# ---------------------------------------------------------------- Kerr
def delta(r, a):
    """Δ(r) = r² - 2Mr + a²  (forma directa)."""
    return r * r - 2 * M * r + a * a


def horizontes(a):
    s = math.sqrt(M * M - a * a)
    return M + s, M - s  # r_plus (externo), r_minus (interno, Cauchy)


def R_kerr(r, a, b):
    """Potencial radial nulo ecuatorial (E=1, L=b_fis): R = ((r²+a²) - a b)² - Δ (b-a)²."""
    return (r * r + a * a - a * b) ** 2 - delta(r, a) * (b - a) ** 2


def dR_kerr(r, a, b):
    return 2 * (r * r + a * a - a * b) * (2 * r) - (2 * r - 2 * M) * (b - a) ** 2


def orbitas_fotonicas(a):
    """Condición de órbita circular ecuatorial: r^{3/2} - 3M r^{1/2} ± 2 a M^{1/2} = 0."""
    f_pro = lambda r: r ** 1.5 - 3 * M * math.sqrt(r) + 2 * a * math.sqrt(M)
    f_ret = lambda r: r ** 1.5 - 3 * M * math.sqrt(r) - 2 * a * math.sqrt(M)
    r_pro = brentq(f_pro, 1.0 * M, 3.0 * M, xtol=XTOL, rtol=RTOL, maxiter=500)
    r_ret = brentq(f_ret, 3.0 * M, 4.0 * M, xtol=XTOL, rtol=RTOL, maxiter=500)
    b_pro_fis = 3 * math.sqrt(M * r_pro) - a     # > 0
    b_ret_fis = -(3 * math.sqrt(M * r_ret) + a)  # < 0
    # Comprobaciones independientes
    bard_pro = 2 * M * (1 + math.cos(2.0 / 3.0 * math.acos(-a / M)))
    bard_ret = 2 * M * (1 + math.cos(2.0 / 3.0 * math.acos(a / M)))
    chk = {
        "bardeen_r_pro_abs_err": abs(r_pro - bard_pro),
        "bardeen_r_ret_abs_err": abs(r_ret - bard_ret),
        "R_residual_pro": R_kerr(r_pro, a, b_pro_fis),
        "dR_residual_pro": dR_kerr(r_pro, a, b_pro_fis),
        "R_residual_ret": R_kerr(r_ret, a, b_ret_fis),
        "dR_residual_ret": dR_kerr(r_ret, a, b_ret_fis),
    }
    if a > 0:
        bf = lambda r: -(r ** 3 - 3 * M * r ** 2 + a * a * r + a * a * M) / (a * (r - M))
        chk["formula_alt_b_pro_abs_err"] = abs(bf(r_pro) - b_pro_fis)
        chk["formula_alt_b_ret_abs_err"] = abs(bf(r_ret) - b_ret_fis)
    return r_pro, r_ret, b_pro_fis, b_ret_fis, chk


def tabla_sombra():
    filas = []
    for a in SPINS:
        r_pro, r_ret, bpf, brf, chk = orbitas_fotonicas(a)
        b_minus = -bpf          # pantalla: prógrado a la izquierda (<0)
        b_plus = -brf           # retrógrado a la derecha (>0)
        D = b_plus - b_minus
        filas.append({
            "a_over_M": a,
            "r_plus_horizon": horizontes(a)[0],
            "r_ph_minus_prograde": r_pro,
            "r_ph_plus_retrograde": r_ret,
            "b_minus": b_minus,
            "b_plus": b_plus,
            "D": D,
            "D_pct_vs_6sqrt3": 100.0 * (D - D0) / D0,
            "delta_x": 0.5 * (b_plus + b_minus),
            "checks": chk,
        })
    return filas


# ---------------------------------------------------------------- Horizonte interno
def blueshift(a=0.94):
    rp, rm = horizontes(a)
    gap = rp - rm

    def inv_abs_delta(eps):
        d_estable = eps * (eps - gap)        # Δ(r_- + ε) factorizado, sin cancelación
        d_directo = delta(rm + eps, a)
        return 1.0 / abs(d_estable), d_estable, d_directo

    out = {"a_over_M": a, "r_plus": rp, "r_minus": rm}
    for eps in (0.5, 1e-3, 1e-6, 1e-7, 1e-9):
        inv, de, dd = inv_abs_delta(eps)
        out[f"eps={eps:g}"] = {"r": rm + eps, "Delta_factorizado": de, "Delta_directo": dd,
                               "rel_diff_formas": abs(de - dd) / abs(de), "inv_abs_Delta": inv}
    ref = 1.5 * M
    out["ref_r=1.5M"] = {"Delta": delta(ref, a), "inv_abs_Delta": 1 / abs(delta(ref, a)),
                         "nota": "r = 1.5M > r_plus: fuera del horizonte (Delta > 0)"}
    i05 = out["eps=0.5"]["inv_abs_Delta"]
    i6 = out["eps=1e-06"]["inv_abs_Delta"]
    i7 = out["eps=1e-07"]["inv_abs_Delta"]
    out["ratio_eps1e-6_vs_eps0.5"] = i6 / i05
    out["ratio_eps1e-6_vs_ref1.5M"] = i6 / out["ref_r=1.5M"]["inv_abs_Delta"]
    out["scaling_1e-7_vs_1e-6"] = i7 / i6
    out["prediccion_lineal_1/(eps*gap)_eps1e-6"] = 1 / (1e-6 * gap)
    # Gravedad superficial del horizonte interno (fórmula conocida) y blueshift exponencial
    kappa_m = gap / (2 * (rm * rm + a * a))
    out["kappa_minus"] = kappa_m
    out["blueshift_exp_kappa_v"] = {f"v={v}M": math.exp(kappa_m * v) for v in (10, 50, 100)}
    return out


# ---------------------------------------------------------------- Teo
# Métrica de Teo (1998), K = 1, b(r) = r0, N = exp(-r0/r), ω = 2J/r³.
# Nulas ecuatoriales: (1 - b(r)/r)^{-1} ṙ² = P(r) = (1 - ω b)²/N² - b²/r²   (b = L/E físico)
# Pasa la garganta  ⇔  P(r) > 0 para todo r ≥ r0.
XS = np.concatenate([np.linspace(1.0, 3.0, 20001), np.geomspace(3.0, 400.0, 20001)[1:]])


def F_crit(j, signo):
    """b_crit / r0 adimensional (x = r/r0, j = J/r0²).
    signo=+1 co-rotante: b < x/(e^{-1/x} + 2j/x²);  signo=-1 contra-rotante: |b| < x/(e^{-1/x} - 2j/x²)."""
    den = np.exp(-1.0 / XS) + signo * 2 * j / XS ** 2
    if np.any(den <= 0):
        return np.nan, np.nan
    g = XS / den
    k = int(np.argmin(g))
    lo, hi = XS[max(k - 1, 0)], XS[min(k + 1, len(XS) - 1)]
    fun = lambda x: x / (math.exp(-1.0 / x) + signo * 2 * j / x ** 2)
    if k == 0:
        return float(g[0]), 1.0  # mínimo en la garganta
    res = minimize_scalar(fun, bounds=(lo, hi), method="bounded", options={"xatol": 1e-14})
    return float(min(res.fun, g[k])), float(res.x)


def calibrar_teo(b_pro_abs, b_ret_abs):
    objetivo = b_ret_abs / b_pro_abs
    h = lambda j: F_crit(j, -1)[0] / F_crit(j, +1)[0] - objetivo
    j = brentq(h, 0.0, 0.18, xtol=1e-15, rtol=RTOL)
    Fp, xp = F_crit(j, +1)
    Fm, xm = F_crit(j, -1)
    r0 = b_pro_abs / Fp
    return {"j=J/r0^2": j, "r0": r0, "J": j * r0 * r0,
            "x_min_corotante": xp, "x_min_contrarrotante": xm,
            "b_crit_co": r0 * Fp, "b_crit_contra": r0 * Fm}


def P_teo(r, b, r0, J):
    N = np.exp(-r0 / r)
    w = 2 * J / r ** 3
    return (1 - w * b) ** 2 / N ** 2 - b ** 2 / r ** 2


def min_P_teo(b, r0, J):
    r = r0 * XS
    p = P_teo(r, b, r0, J)
    k = int(np.argmin(p))
    sign_ok = bool(np.all(1 - 2 * J / r ** 3 * b > 0))  # E - ωL > 0 (rayo hacia el futuro)
    return float(p[k]), float(r[k]), sign_ok


def min_R_kerr_fuera(a, b, rp):
    r = rp * (1 + 1e-12) + (XS - 1.0) * 2.0  # malla de r_+ a ~800M
    rr = R_kerr(r, a, b)
    return float(rr.min())


def transmision(a=0.94, n=2001):
    r_pro, r_ret, bpf, brf, _ = orbitas_fotonicas(a)
    b_minus, b_plus = -bpf, -brf
    rp, rm = horizontes(a)
    cal = calibrar_teo(bpf, -brf)
    r0, J = cal["r0"], cal["J"]
    # Rejilla abierta (extremos excluidos)
    bs = np.linspace(b_minus, b_plus, n + 2)[1:-1]
    kerr_capturados = 0
    kerr_transmitidos = 0
    teo_transmitidos = 0
    teo_minP = []
    teo_sign = True
    for bscr in bs:
        bfis = -bscr
        # Kerr: R(r) > 0 en toda la región exterior ⇒ sin punto de retorno ⇒ cae al horizonte.
        if min_R_kerr_fuera(a, bfis, rp) > 0:
            kerr_capturados += 1
        # Desde el OTRO espacio asintótico ningún rayo causal alcanza nuestro exterior
        # (estructura causal de Kerr maximal: III → II → nuevo universo por r_-, nunca I).
        kerr_transmitidos += 0
        mp, _, ok = min_P_teo(bfis, r0, J)
        teo_minP.append(mp)
        teo_sign &= ok
        if mp > 0 and ok:
            teo_transmitidos += 1
    # Control: rayos justo fuera de la ventana deben reflejarse en Teo y dispersarse en Kerr
    ctrl = {}
    for nombre, bscr in (("b_minus-1e-3", b_minus - 1e-3), ("b_plus+1e-3", b_plus + 1e-3)):
        bfis = -bscr
        ctrl[nombre] = {"teo_minP": min_P_teo(bfis, r0, J)[0],
                        "kerr_minR_fuera": min_R_kerr_fuera(a, bfis, rp)}
    # Lectura exterior del Teo calibrado
    bm_teo = -cal["b_crit_co"]
    bp_teo = cal["b_crit_contra"]
    D_k, dx_k = b_plus - b_minus, 0.5 * (b_plus + b_minus)
    D_t, dx_t = bp_teo - bm_teo, 0.5 * (bp_teo + bm_teo)
    return {
        "a_over_M": a, "n_rayos": n, "b_minus": b_minus, "b_plus": b_plus,
        "kerr": {"capturados": kerr_capturados, "transmitidos_desde_otro_lado": kerr_transmitidos,
                 "fraccion_transmitida_pct": 100.0 * kerr_transmitidos / n,
                 "fraccion_capturada_pct": 100.0 * kerr_capturados / n},
        "teo": {"calibracion": cal, "transmitidos": teo_transmitidos,
                "fraccion_transmitida_pct": 100.0 * teo_transmitidos / n,
                "min_de_minP_en_ventana": float(min(teo_minP)),
                "E_menos_omegaL_positivo_en_todos": teo_sign,
                "omega_throat_r0": 2 * J / r0 ** 3},
        "controles_fuera_de_ventana": ctrl,
        "lectura_exterior": {"kerr": {"D": D_k, "delta_x": dx_k},
                             "teo": {"D": D_t, "delta_x": dx_t},
                             "rel_err_D": abs(D_t - D_k) / D_k,
                             "rel_err_delta_x": abs(dx_t - dx_k) / abs(dx_k)},
    }


def main():
    res = {
        "meta": {"python": sys.version, "numpy": np.__version__, "scipy": scipy.__version__,
                 "platform": platform.platform(), "M": M, "D0_6sqrt3": D0,
                 "script_sha256": hashlib.sha256(open(__file__, "rb").read()).hexdigest()},
        "sombra_ecuatorial": tabla_sombra(),
        "horizonte_interno": blueshift(0.94),
        "transmision": transmision(0.94, 2001),
    }
    os.makedirs("salidas", exist_ok=True)
    with open(os.path.join("salidas", "mediciones.json"), "w", encoding="utf-8") as f:
        json.dump(res, f, indent=2, ensure_ascii=False)
    # Resumen legible
    print(f"{'a':>5} {'r_pro':>10} {'r_ret':>10} {'b_minus':>11} {'b_plus':>11} {'D':>11} {'dD%':>9} {'delta_x':>9}")
    for f_ in res["sombra_ecuatorial"]:
        print(f"{f_['a_over_M']:5.2f} {f_['r_ph_minus_prograde']:10.6f} {f_['r_ph_plus_retrograde']:10.6f} "
              f"{f_['b_minus']:11.6f} {f_['b_plus']:11.6f} {f_['D']:11.6f} {f_['D_pct_vs_6sqrt3']:9.4f} {f_['delta_x']:9.6f}")
    h = res["horizonte_interno"]
    print("ratio 1/|Δ| eps 1e-6 vs 0.5:", h["ratio_eps1e-6_vs_eps0.5"], " escalado 1e-7/1e-6:", h["scaling_1e-7_vs_1e-6"])
    t = res["transmision"]
    print("Kerr transm %:", t["kerr"]["fraccion_transmitida_pct"], " capturados %:", t["kerr"]["fraccion_capturada_pct"])
    print("Teo transm %:", t["teo"]["fraccion_transmitida_pct"], " cal:", t["teo"]["calibracion"])
    print("lectura:", t["lectura_exterior"])
    print("controles:", t["controles_fuera_de_ventana"])


if __name__ == "__main__":
    main()
