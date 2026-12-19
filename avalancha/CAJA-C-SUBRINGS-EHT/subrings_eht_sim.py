# -*- coding: utf-8 -*-
"""
Caja C — Subanillos relativistas (n = 1..4) y contraste ciego con EHT M87* 2017.

Parte A: distancias al parámetro crítico eps_n = |b_n - b_c|/b_c donde la desviación
         alpha = phi_total - pi alcanza n*pi, en tres ramas:
           1) Schwarzschild exterior (M = 1, b_c = 3*sqrt(3)),
           2) Ellis-Bronnikov reflejada (r0 = 1, b > r0),
           3) Ellis-Bronnikov transmitida (r0 = 1, b < r0, l de -inf a +inf).
         Cada rama se calcula con DOS métodos independientes (cuadratura scipy y forma
         cerrada elíptica) y las raíces con brentq (xtol/rtol ~1e-15).
Parte B: ajuste de anillo J0 gaussiano a las 8 tablas públicas del EHT y escaneo de la
         fracción eta de flujo central (disco uniforme) "del otro lado".

Salida: salidas/mediciones.json
"""
import os
# Máximo 2 hilos (regla del encargo); debe fijarse antes de importar numpy.
for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "NUMEXPR_NUM_THREADS"):
    os.environ[_v] = "2"

import json
import math
import glob
import hashlib
import numpy as np
from scipy import integrate, optimize, special

AQUI = os.path.dirname(os.path.abspath(__file__))
SALIDAS = os.path.join(AQUI, "salidas")
os.makedirs(SALIDAS, exist_ok=True)

EXP_MPI = math.exp(-math.pi)  # 0.04321391826377226
QUAD = dict(epsabs=1e-15, epsrel=2e-14, limit=500)

# ===========================================================================
# PARTE A — Subanillos
# ===========================================================================

# ---------- Rama 1: Schwarzschild (M = 1). Parámetro: delta = r0 - 3 > 0 ----------
B_C_SCH = 3.0 * math.sqrt(3.0)


def sch_eps(delta):
    """eps = b/b_c - 1 sin cancelación: b²/b_c² - 1 = delta²(r0+6)/(27(r0-2))."""
    r0 = 3.0 + delta
    x = delta * delta * (r0 + 6.0) / (27.0 * (r0 - 2.0))
    return x / (math.sqrt(1.0 + x) + 1.0)


def sch_alpha_quad(delta):
    """Desviación por cuadratura. u = 1/r, (du/dphi)² = G(u) = 1/b² - u² + 2u³.
    G(u) = (u0 - u) P(u),  P(u) = (u + u0) - 2(u² + u u0 + u0²).
    Con u = u0 (1 - t²): phi_total = 2 ∫_0^1 2 sqrt(u0) dt / sqrt(P)."""
    u0 = 1.0 / (3.0 + delta)
    c = 2.0 * u0 * (1.0 - 3.0 * u0)          # P(u0) > 0, pequeño cerca del crítico

    def f(t):
        u = u0 * (1.0 - t * t)
        P = (u + u0) - 2.0 * (u * u + u * u0 + u0 * u0)
        return 2.0 * math.sqrt(u0) / math.sqrt(P)

    # puntos de corte geométricos alrededor de la anchura del pico logarítmico
    s = math.sqrt(c / u0)
    cortes = [0.0]
    x = s / 8.0
    while x < 1.0:
        cortes.append(x)
        x *= 4.0
    cortes.append(1.0)
    tot = 0.0
    for a, b in zip(cortes[:-1], cortes[1:]):
        tot += integrate.quad(f, a, b, **QUAD)[0]
    return 2.0 * tot - math.pi


def sch_alpha_eliptica(delta):
    """Fórmula de Darwin (control independiente, válida para n pequeño).
    alpha = -pi + 4 sqrt(r0/Q) [K(k) - F(zeta,k)], Q = sqrt((r0-2)(r0+6))."""
    r0 = 3.0 + delta
    Q = math.sqrt((r0 - 2.0) * (r0 + 6.0))
    m = (Q - r0 + 6.0) / (2.0 * Q)
    zeta = math.asin(math.sqrt((Q - r0 + 2.0) / (Q - r0 + 6.0)))
    return -math.pi + 4.0 * math.sqrt(r0 / Q) * (special.ellipk(m) - special.ellipkinc(zeta, m))


# ---------- Rama 2: Ellis-Bronnikov reflejada (r0 = 1, b = 1 + eps) ----------
def ebr_alpha_quad(eps):
    """(dl/dphi)² = (l²+1)²/b² - (l²+1). Sustitución l = sqrt(b²-1) cosh w:
    dphi = b dw / sqrt((b²-1) cosh² w + 1),  phi_total = 2 ∫_0^inf."""
    b = 1.0 + eps
    c = eps * (2.0 + eps)                      # b² - 1 sin cancelación
    f = lambda w: b / math.sqrt(c * math.cosh(w) ** 2 + 1.0)
    wstar = math.acosh(max(1.0, 1.0 / math.sqrt(c))) if c < 1 else 1.0
    wmax = wstar + 80.0
    cortes = [0.0, 0.5 * wstar, wstar, wstar + 2.0, wstar + 10.0, wmax]
    cortes = sorted(set(cortes))
    tot = sum(integrate.quad(f, a, bb, **QUAD)[0] for a, bb in zip(cortes[:-1], cortes[1:]))
    return 2.0 * tot - math.pi


def ebr_alpha_eliptica(eps):
    """phi_total = 2 K(k), k = r0/b; 1 - k² = eps(2+eps)/(1+eps)² (ellipkm1 exacto)."""
    p = eps * (2.0 + eps) / (1.0 + eps) ** 2
    return 2.0 * special.ellipkm1(p) - math.pi


# ---------- Rama 3: Ellis-Bronnikov transmitida (r0 = 1, b = 1 - eps) ----------
def ebt_alpha_quad(eps):
    """Integración literal de l = -inf a +inf a través de l = 0.
    Sustitución l = sqrt(1-b²) sinh w: dphi = b dw / sqrt((1-b²) sinh² w + 1)."""
    b = 1.0 - eps
    c = eps * (2.0 - eps)                      # 1 - b²
    f = lambda w: b / math.sqrt(c * math.sinh(w) ** 2 + 1.0)
    wstar = math.asinh(1.0 / math.sqrt(c))
    wmax = wstar + 80.0
    cortes = sorted(set([0.0, 0.5 * wstar, wstar, wstar + 2.0, wstar + 10.0, wmax]))
    medio = sum(integrate.quad(f, a, bb, **QUAD)[0] for a, bb in zip(cortes[:-1], cortes[1:]))
    # integrando par en w (y en l): ∫_{-inf}^{+inf} = 2 ∫_0^{inf}
    return 2.0 * medio - math.pi


def ebt_alpha_eliptica(eps):
    """phi_total = 2 k K(k), k = b/r0 = 1 - eps; 1 - k² = eps(2 - eps)."""
    k = 1.0 - eps
    return 2.0 * k * special.ellipkm1(eps * (2.0 - eps)) - math.pi


RAMAS = {
    "schwarzschild": dict(alpha_quad=sch_alpha_quad, alpha_ell=sch_alpha_eliptica,
                          param="delta=r0-3", to_eps=sch_eps, lo=1e-13, hi=50.0,
                          b_crit=B_C_SCH),
    "ellis_bronnikov_reflejada": dict(alpha_quad=ebr_alpha_quad, alpha_ell=ebr_alpha_eliptica,
                                      param="eps", to_eps=lambda e: e, lo=1e-15, hi=50.0,
                                      b_crit=1.0),
    "ellis_bronnikov_transmitida": dict(alpha_quad=ebt_alpha_quad, alpha_ell=ebt_alpha_eliptica,
                                        param="eps", to_eps=lambda e: e, lo=1e-15, hi=0.999999,
                                        b_crit=1.0),
}


def raiz(alpha_fn, objetivo, lo, hi):
    """Raíz en log(parámetro): alpha decrece al alejarse del crítico."""
    g = lambda s: alpha_fn(math.exp(s)) - objetivo
    s = optimize.brentq(g, math.log(lo), math.log(hi), xtol=1e-15, rtol=8.9e-16, maxiter=500)
    return math.exp(s)


def parte_A():
    res = {"exp_menos_pi": EXP_MPI, "definicion": "alpha = phi_total - pi; eps_n = |b_n-b_c|/b_c con alpha(b_n) = n*pi",
           "ramas": {}}
    for nombre, R in RAMAS.items():
        filas = []
        for n in (1, 2, 3, 4):
            obj = n * math.pi
            pq = raiz(R["alpha_quad"], obj, R["lo"], R["hi"])
            eq = R["to_eps"](pq)
            fila = {"n": n, "eps_quad": eq, "alpha_quad_en_raiz_menos_npi": R["alpha_quad"](pq) - obj}
            try:
                pe = raiz(R["alpha_ell"], obj, R["lo"], R["hi"])
                ee = R["to_eps"](pe)
                fila["eps_eliptica"] = ee
                fila["dif_rel_quad_vs_eliptica"] = abs(eq - ee) / ee
            except Exception as exc:  # la fórmula de Darwin puede perder precisión
                fila["eps_eliptica"] = None
                fila["error_eliptica"] = repr(exc)
            fila["b_n"] = R["b_crit"] * (1.0 + eq) if nombre != "ellis_bronnikov_transmitida" else R["b_crit"] * (1.0 - eq)
            filas.append(fila)
        cocientes = []
        for a, b in zip(filas[:-1], filas[1:]):
            r = b["eps_quad"] / a["eps_quad"]
            cocientes.append({"par": f"eps{b['n']}/eps{a['n']}", "cociente": r,
                              "error_rel_pct_vs_exp_menos_pi": 100.0 * (r / EXP_MPI - 1.0)})
        # Ventanas phi_total ∈ [(n+0.5)pi, (n+1.5)pi]  <=>  alpha ∈ [(n-0.5)pi, (n+0.5)pi]
        ventanas = []
        for n in (1, 2, 3, 4):
            e_lo = R["to_eps"](raiz(R["alpha_quad"], (n + 0.5) * math.pi, R["lo"], R["hi"]))
            e_hi = R["to_eps"](raiz(R["alpha_quad"], (n - 0.5) * math.pi, R["lo"], R["hi"]))
            ventanas.append({"n": n, "eps_min": e_lo, "eps_max": e_hi, "anchura": e_hi - e_lo})
        for a, b in zip(ventanas[:-1], ventanas[1:]):
            b["cociente_anchura_vs_anterior"] = b["anchura"] / a["anchura"]
            b["error_rel_pct_vs_exp_menos_pi"] = 100.0 * (b["cociente_anchura_vs_anterior"] / EXP_MPI - 1.0)
        res["ramas"][nombre] = {"parametro_raiz": R["param"], "b_crit": R["b_crit"],
                                "puntos": filas, "cocientes": cocientes, "ventanas": ventanas}
        print(f"[A] {nombre}")
        for f in filas:
            print(f"    n={f['n']} eps={f['eps_quad']:.15e}  ell={f.get('eps_eliptica')}  "
                  f"dif={f.get('dif_rel_quad_vs_eliptica')}")
        for c in cocientes:
            print(f"    {c['par']} = {c['cociente']:.12f}  err={c['error_rel_pct_vs_exp_menos_pi']:+.6f} %")
    return res


# ===========================================================================
# PARTE B — EHT M87* 2017
# ===========================================================================
UAS = math.pi / 180.0 / 3600.0 / 1e6     # 1 µas en radianes
RHO_INTRASITIO = 0.1                      # Gλ, umbral sellado en HIPOTESIS H4


def leer_eht():
    rutas = sorted(glob.glob(os.path.join(AQUI, "material", "eht_m87_2017", "SR1_M87_2017_*_StokesI.csv")))
    assert len(rutas) == 8, rutas
    bloques, info = [], []
    for r in rutas:
        d = np.loadtxt(r, delimiter=",", comments="#", usecols=(3, 4, 5, 7))
        with open(r, "rb") as fh:
            h = hashlib.sha256(fh.read()).hexdigest()
        info.append({"archivo": os.path.basename(r), "filas": int(d.shape[0]), "sha256": h})
        bloques.append(d)
    d = np.vstack(bloques)
    u, v, amp, sig = d[:, 0], d[:, 1], d[:, 2], d[:, 3]
    rho = np.hypot(u, v) / 1e9           # columnas en λ -> Gλ
    ok = np.isfinite(amp) & np.isfinite(sig) & (sig > 0)
    return rho[ok], amp[ok], sig[ok], info


def ring_unit(rho, R0, sw):
    """V_ring_unit(rho) = exp(-2 (pi sw rho)²) J0(2 pi R0 rho); R0, sw en µas, rho en Gλ."""
    x = rho * 1e9 * UAS
    return np.exp(-2.0 * (math.pi * sw * x) ** 2) * special.j0(2.0 * math.pi * R0 * x)


def core_unit(rho, R_in):
    """Disco uniforme: 2 J1(z)/z, z = 2 pi R_in rho."""
    z = 2.0 * math.pi * R_in * rho * 1e9 * UAS
    out = np.ones_like(z)
    m = z > 1e-12
    out[m] = 2.0 * special.j1(z[m]) / z[m]
    return out


def modelo(rho, V0, R0, sw, eta):
    return V0 * ((1.0 - eta) * ring_unit(rho, R0, sw) + eta * core_unit(rho, 0.75 * R0))


def metricas(rho, amp, sig, V0, R0, sw, eta):
    m = np.abs(modelo(rho, V0, R0, sw, eta))
    r = amp - m
    chi2 = float(np.sum((r / sig) ** 2))
    return {"chi2": chi2, "rmse_ponderado": math.sqrt(chi2 / rho.size),
            "rmse_sin_ponderar_Jy": float(np.sqrt(np.mean(r ** 2)))}


def ajustar(rho, amp, sig, eta=0.0, fijos=None):
    """Mínimos cuadrados ponderados sobre |V|, varios arranques en 2R0 ∈ 38..46 µas."""
    mejor = None
    for D0 in (38.0, 40.0, 42.0, 44.0, 46.0):
        for sw0 in (2.0, 5.0, 8.0):
            V00 = float(np.median(amp[rho < 1.0])) if np.any(rho < 1.0) else 1.0
            f = lambda p: (amp - np.abs(modelo(rho, p[0], p[1], p[2], eta))) / sig
            sol = optimize.least_squares(f, [V00, D0 / 2.0, sw0],
                                         bounds=([0.0, 10.0, 0.0], [10.0, 35.0, 20.0]),
                                         x_scale=[0.1, 1.0, 1.0], xtol=1e-12, ftol=1e-12, gtol=1e-12,
                                         max_nfev=5000)
            c2 = float(np.sum(sol.fun ** 2))
            if mejor is None or c2 < mejor[0]:
                mejor = (c2, sol.x.copy(), D0, sw0)
    c2, (V0, R0, sw), D0, sw0 = mejor
    return {"V0_Jy": float(V0), "R0_uas": float(R0), "diametro_uas": float(2 * R0),
            "sigma_w_uas": float(sw), "chi2": c2, "arranque_ganador": [D0, sw0]}


def V0_optimo(rho, amp, sig, R0, sw, eta):
    """Reoptimización solo de V0 (lineal): |V_model| = V0·|f|."""
    f = np.abs((1.0 - eta) * ring_unit(rho, R0, sw) + eta * core_unit(rho, 0.75 * R0))
    w = 1.0 / sig ** 2
    return float(np.sum(w * amp * f) / np.sum(w * f * f))


def escanear(rho, amp, sig, fit, etiqueta):
    V0, R0, sw = fit["V0_Jy"], fit["R0_uas"], fit["sigma_w_uas"]
    etas = [0.0, 0.05, 0.10, 0.20, 0.35, 0.50]
    tabla = []
    for eta in etas:
        a = metricas(rho, amp, sig, V0, R0, sw, eta)
        V0b = V0_optimo(rho, amp, sig, R0, sw, eta)
        b = metricas(rho, amp, sig, V0b, R0, sw, eta)
        full = ajustar(rho, amp, sig, eta=eta)
        tabla.append({"eta": eta, "sin_reoptimizar": a,
                      "reoptimizando_V0": dict(b, V0_Jy=V0b),
                      "reoptimizando_todo": {"chi2": full["chi2"],
                                             "rmse_ponderado": math.sqrt(full["chi2"] / rho.size),
                                             "V0_Jy": full["V0_Jy"], "diametro_uas": full["diametro_uas"],
                                             "sigma_w_uas": full["sigma_w_uas"]}})
    c0 = {k: tabla[0][k]["chi2"] for k in ("sin_reoptimizar", "reoptimizando_V0", "reoptimizando_todo")}
    for fila in tabla:
        for k in c0:
            fila[k]["empeora_chi2_pct"] = 100.0 * (fila[k]["chi2"] / c0[k] - 1.0)

    # eta_max (+10 % chi²) por raíz sobre eta ∈ [0, 0.5]
    def chi_rel(eta, modo):
        if modo == "sin_reoptimizar":
            c = metricas(rho, amp, sig, V0, R0, sw, eta)["chi2"]
        else:
            c = metricas(rho, amp, sig, V0_optimo(rho, amp, sig, R0, sw, eta), R0, sw, eta)["chi2"]
        return c / c0[modo] - 1.10

    eta_max = {}
    for modo in ("sin_reoptimizar", "reoptimizando_V0"):
        try:
            eta_max[modo] = optimize.brentq(lambda e: chi_rel(e, modo), 0.0, 0.5, xtol=1e-10)
        except ValueError:
            eta_max[modo] = None
    print(f"[B] {etiqueta}: N={rho.size}  D={fit['diametro_uas']:.3f} µas  sw={fit['sigma_w_uas']:.3f}  "
          f"V0={fit['V0_Jy']:.4f}  rmse_w(eta=0)={tabla[0]['sin_reoptimizar']['rmse_ponderado']:.4f}")
    for fila in tabla:
        print(f"    eta={fila['eta']:.2f} rmse_w={fila['sin_reoptimizar']['rmse_ponderado']:.4f} "
              f"(+{fila['sin_reoptimizar']['empeora_chi2_pct']:.2f}%)  V0re: +{fila['reoptimizando_V0']['empeora_chi2_pct']:.2f}%  "
              f"todo: +{fila['reoptimizando_todo']['empeora_chi2_pct']:.2f}%")
    print(f"    eta_max(+10%) = {eta_max}")
    return {"N": int(rho.size), "ajuste_eta0": fit, "tabla": tabla, "eta_max_chi2_mas10pct": eta_max}


def parte_B():
    rho, amp, sig, info = leer_eht()
    res = {"tablas": info, "N_total": int(rho.size), "umbral_intrasitio_Glambda": RHO_INTRASITIO,
           "rho_max_Glambda": float(rho.max())}
    sel = rho >= RHO_INTRASITIO
    fit_p = ajustar(rho[sel], amp[sel], sig[sel])
    res["principal_sin_intrasitio"] = escanear(rho[sel], amp[sel], sig[sel], fit_p, "sin intra-sitio")
    fit_c = ajustar(rho, amp, sig)
    res["control_conjunto_completo"] = escanear(rho, amp, sig, fit_c, "conjunto completo")
    # Diagnóstico: amplitud media observada cerca del primer nulo del anillo ajustado
    R0 = fit_p["R0_uas"]
    rho_nulo = 2.404825557695773 / (2 * math.pi * R0 * UAS) / 1e9
    ventana = sel & (np.abs(rho - rho_nulo) < 0.25)
    res["diagnostico_nulo"] = {"rho_nulo_Glambda": rho_nulo, "N_ventana_0.25Glambda": int(ventana.sum()),
                               "amp_mediana_obs_Jy": float(np.median(amp[ventana])) if ventana.any() else None,
                               "amp_min_obs_Jy": float(np.min(amp[ventana])) if ventana.any() else None}
    return res


if __name__ == "__main__":
    salida = {"script": "subrings_eht_sim.py", "numpy": np.__version__,
              "scipy": __import__("scipy").__version__}
    salida["parte_A_subanillos"] = parte_A()
    salida["parte_B_eht"] = parte_B()
    with open(os.path.join(SALIDAS, "mediciones.json"), "w", encoding="utf-8") as fh:
        json.dump(salida, fh, indent=2, ensure_ascii=False)
    print("OK -> salidas/mediciones.json")
