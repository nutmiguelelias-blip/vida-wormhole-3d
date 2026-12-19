"""Medicion 3D fuera del plano ecuatorial (a/M = 0.94, inc = 17° M87* y 76°) de:
1. Diametros horizontal y vertical polar de la sombra 3D de Kerr (explicacion exacta de PA2).
2. Exponente de Lyapunov 3D anisotropo e^(-gamma(psi)) en Kerr frente a biseccion directa 3D de subanillos.
3. Subanillos 3D reflejados (rho > rho_c) vs transmitidos del otro lado (rho < rho_c, ell < 0) en el
   agujero de gusano rotante de Teo (a/M = 0.94): prueba de si la aproximacion por encima (+) vs por debajo (-)
   sobrevive fuera del ecuador con arrastre de marco.
"""
from __future__ import annotations

import ctypes
import json
import math
import os
from pathlib import Path

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def _find_shared_lib(stem: str) -> Path:
    if os.name == "nt":
        return HERE / f"{stem}.dll"
    for ext in (".so", ".dylib"):
        cand = HERE / f"{stem}{ext}"
        if cand.is_file():
            return cand
    return HERE / f"{stem}.so"


DLL_PATH = _find_shared_lib("raytracer3d_v2_traversal")


def kerr_lam_eta(r: float, a: float) -> tuple[float, float]:
    lam = -(r**3 - 3.0 * r**2 + a**2 * r + a**2) / (a * (r - 1.0))
    eta = -(r**3 * (r**3 - 6.0 * r**2 + 9.0 * r - 4.0 * a**2)) / (a**2 * (r - 1.0) ** 2)
    return lam, eta


def kerr_lyapunov_half_orbit(r0: float, a: float) -> float:
    """Exponente de Lyapunov exacto gamma(r0) por media orbita polar (entre cruces ecuatoriales consecutivos)."""
    if abs(a) < 1e-12:
        return math.pi
    lam, eta = kerr_lam_eta(r0, a)
    # R(r) = (r^2 + a^2 - a*lam)^2 - Delta*(eta + (lam - a)^2), con R(r0)=R'(r0)=0
    # R''(r0) = 8 r0^2 + 4 (r0^2 + a^2 - a*lam) - 2*(eta + (lam - a)^2) = 12 r0^2 - 4*(r0^2+a^2-a*lam)...
    # Calculemos R''(r0) exacto derivando dos veces:
    # f(r) = r^2 + a^2 - a*lam, K = eta + (lam - a)^2 = f(r0)^2 / Delta(r0)
    # R(r) = f(r)^2 - (r^2 - 2r + a^2)*K
    # R'(r) = 4 r f(r) - (2r - 2)*K
    # R''(r) = 4 f(r) + 8 r^2 - 2 K
    f0 = r0 * r0 + a * a - a * lam
    D0 = r0 * r0 - 2.0 * r0 + a * a
    K = (f0 * f0) / D0
    Rpp = 4.0 * f0 + 8.0 * r0 * r0 - 2.0 * K

    # Integral polar de media orbita G_th / 2 = 2 * int_{0}^{u_+} du / sqrt(Theta(u)), con u = cos(theta)
    # Theta(u) = eta + (a^2 - eta - lam^2)*u^2 - a^2*u^4  (tras dividir por 1-u^2? Cuidado!)
    # Con u = cos(theta): du = -sin(theta) dtheta => dtheta / sqrt(Theta) = -du / sqrt((1-u^2)*Theta(theta))
    # Y (1 - u^2)*Theta(theta) = (1 - u^2)*eta - u^2*(lam^2 - a^2*(1 - u^2)^2)? Revisemos:
    # Theta(theta) = eta - cos^2(theta)*(lam^2/sin^2(theta) - a^2)
    # => sin^2(theta)*Theta(theta) = (1 - u^2)*eta - u^2*lam^2 + a^2*u^2*(1 - u^2)
    #                              = eta - (eta + lam^2 - a^2)*u^2 - a^2*u^4
    # Sea P(u^2) = eta - B*u^2 - a^2*u^4 con B = eta + lam^2 - a^2.
    # Para u_+^2 (raiz positiva de P(w) = 0):
    if eta <= 1e-14:
        # Orbita ecuatorial limite: frecuencia polar pequenisima -> G_th/2 = pi / sqrt(1 - lam^2...):
        # En u -> 0, P(u^2) ≈ eta - (lam^2 - a^2)*u^2 => int_0^{u_+} du / sqrt(eta - C u^2) = pi / (2 sqrt(C))
        C = lam * lam - a * a
        half_Gth = math.pi / math.sqrt(C)
    else:
        B = eta + lam * lam - a * a
        disc = math.sqrt(B * B + 4.0 * a * a * eta)
        u_plus_sq = (-B + disc) / (2.0 * a * a)
        u_plus = math.sqrt(max(0.0, u_plus_sq))
        # Sustitucion u = u_plus * sin(chi), chi in [0, pi/2] elimina la singularidad 1/sqrt(u_+ - u)!
        # P(u^2) = a^2 * (u_+^2 - u^2) * (u^2 + |u_-^2|) donde -u_-^2 = (-B - disc)/(2 a^2) => |u_-^2| = (B + disc)/(2 a^2)
        u_minus_abs_sq = (B + disc) / (2.0 * a * a)

        def integrand(chi: float) -> float:
            s = math.sin(chi)
            return 1.0 / math.sqrt(a * a * (u_plus_sq * s * s + u_minus_abs_sq))

        val, _ = quad(integrand, 0.0, 0.5 * math.pi, epsabs=1e-14, epsrel=1e-14)
        half_Gth = 2.0 * val

    return math.sqrt(0.5 * Rpp) * half_Gth


def bardeen_critical_curve(a: float, inc_deg: float, n_pts: int = 4000) -> dict:
    th = math.radians(inc_deg)
    st, ct = math.sin(th), math.cos(th)
    r_pro = 2.0 * (1.0 + math.cos((2.0 / 3.0) * math.acos(-a)))
    r_ret = 2.0 * (1.0 + math.cos((2.0 / 3.0) * math.acos(a)))
    rs = np.linspace(r_pro + 1e-11, r_ret - 1e-11, n_pts)
    alphas, betas, r_valid = [], [], []
    for r in rs:
        lam, eta = kerr_lam_eta(float(r), a)
        b2 = eta + a * a * ct * ct - (lam * lam) * (ct * ct) / (st * st)
        if b2 >= 0.0:
            alphas.append(-lam / st)
            betas.append(math.sqrt(b2))
            r_valid.append(float(r))
    alphas_a = np.array(alphas)
    betas_a = np.array(betas)
    r_va = np.array(r_valid)
    # Extremos exactos horizontal (donde beta -> 0) y vertical (donde d(beta)/dr = 0)
    a_min, a_max = float(alphas_a[0]), float(alphas_a[-1])
    idx_top = int(np.argmax(betas_a))
    b_max = float(betas_a[idx_top])
    r_top = float(r_va[idx_top])
    a_mid = 0.5 * (a_min + a_max)
    # Interpolacion de beta en alpha = a_mid
    idx_mid = int(np.argmin(np.abs(alphas_a - a_mid)))
    b_at_mid = float(betas_a[idx_mid])
    r_at_mid = float(r_va[idx_mid])

    return {
        "inc_deg": inc_deg,
        "alpha_pro": a_min,
        "alpha_retro": a_max,
        "D_horiz": a_max - a_min,
        "D_horiz_delta_pct_vs_6sqrt3": 100.0 * ((a_max - a_min) / (6.0 * math.sqrt(3.0)) - 1.0),
        "D_vert_max": 2.0 * b_max,
        "D_vert_max_delta_pct_vs_6sqrt3": 100.0 * ((2.0 * b_max) / (6.0 * math.sqrt(3.0)) - 1.0),
        "D_vert_at_centroid": 2.0 * b_at_mid,
        "centroid_alpha": a_mid,
        "r_orbit_pro_edge": float(r_va[0]),
        "r_orbit_retro_edge": float(r_va[-1]),
        "r_orbit_polar_top": r_top,
        "r_orbit_polar_centroid": r_at_mid,
        "gamma_pro_edge": kerr_lyapunov_half_orbit(float(r_va[0]), a),
        "gamma_retro_edge": kerr_lyapunov_half_orbit(float(r_va[-1]), a),
        "gamma_polar_centroid": kerr_lyapunov_half_orbit(r_at_mid, a),
        "exp_neg_gamma_pro": math.exp(-kerr_lyapunov_half_orbit(float(r_va[0]), a)),
        "exp_neg_gamma_retro": math.exp(-kerr_lyapunov_half_orbit(float(r_va[-1]), a)),
        "exp_neg_gamma_polar": math.exp(-kerr_lyapunov_half_orbit(r_at_mid, a)),
    }


def main() -> None:
    lib = ctypes.CDLL(str(DLL_PATH))
    lib.verify_zamo_throat_3d.argtypes = [ctypes.POINTER(ctypes.c_double)]
    lib.verify_zamo_throat_3d.restype = ctypes.c_int
    lib.trace_single_kerr_3d.argtypes = [
        ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
    ]
    lib.trace_single_kerr_3d.restype = ctypes.c_int
    lib.trace_single_teo_3d.argtypes = [
        ctypes.c_double, ctypes.c_double, ctypes.c_double, ctypes.c_double,
        ctypes.c_double, ctypes.c_double,
        ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_double),
    ]
    lib.trace_single_teo_3d.restype = ctypes.c_int

    # 1. Verificar tetrada ZAMO exacta en ell = 0
    zm = (ctypes.c_double * 3)()
    assert lib.verify_zamo_throat_3d(zm) == 0
    zamo_audit = {
        "H_err_at_throat_t0": float(zm[0]),
        "H_err_max_crossing": float(zm[1]),
        "ell_after_crossing": float(zm[2]),
    }

    def eval_kerr(a: float, th_rad: float, alpha: float, beta: float):
        oi = (ctypes.c_int * 2)()
        od = (ctypes.c_double * 2)()
        lib.trace_single_kerr_3d(a, th_rad, alpha, beta, oi, od)
        return int(oi[0]), int(oi[1]), float(od[0]), float(od[1])

    def eval_teo(r0: float, J: float, dPhi: float, th_rad: float, alpha: float, beta: float):
        oi = (ctypes.c_int * 3)()
        od = (ctypes.c_double * 2)()
        lib.trace_single_teo_3d(r0, J, dPhi, th_rad, alpha, beta, oi, od)
        return int(oi[0]), int(oi[1]), int(oi[2]), float(od[0]), float(od[1])

    # 2. Geometria 3D de la sombra de Kerr (a = 0.94) en 17° (M87*), 55°, 76° y 89.5° (~ecuatorial)
    kerr_shadows = {}
    for inc in (17.0, 55.0, 76.0, 89.5):
        bc = bardeen_critical_curve(0.94, inc)
        th_r = math.radians(inc)
        # Biseccion 3D directa de bordes horizontal y vertical por trazado RK4
        lo, hi = bc["centroid_alpha"], bc["alpha_pro"] - 1.0
        for _ in range(46):
            mid = 0.5 * (lo + hi)
            if eval_kerr(0.94, th_r, mid, 0.0)[0] == 1:
                lo = mid
            else:
                hi = mid
        a_pro_3d = 0.5 * (lo + hi)

        lo, hi = bc["centroid_alpha"], bc["alpha_retro"] + 1.0
        for _ in range(46):
            mid = 0.5 * (lo + hi)
            if eval_kerr(0.94, th_r, mid, 0.0)[0] == 1:
                lo = mid
            else:
                hi = mid
        a_ret_3d = 0.5 * (lo + hi)

        lo, hi = 0.0, 6.5
        for _ in range(46):
            mid = 0.5 * (lo + hi)
            if eval_kerr(0.94, th_r, bc["centroid_alpha"], mid)[0] == 1:
                lo = mid
            else:
                hi = mid
        b_top_3d = 0.5 * (lo + hi)

        bc["ray3d_D_horiz"] = a_ret_3d - a_pro_3d
        bc["ray3d_D_vert_at_centroid"] = 2.0 * b_top_3d
        bc["ray3d_vs_bardeen_horiz_diff"] = abs((a_ret_3d - a_pro_3d) - bc["D_horiz"])
        bc["ray3d_vs_bardeen_vert_diff"] = abs(2.0 * b_top_3d - bc["D_vert_at_centroid"])
        kerr_shadows[f"{inc:.1f}deg"] = bc

    # 3. Subanillos 3D fuera del ecuador en el Agujero de Gusano Rotante de Teo (a_eff = 0.94, dPhi = 0)
    # Medimos en inc = 17° (M87*) e inc = 76° para 3 direcciones alrededor de la sombra:
    # psi = 180° (lado progrado, alpha < 0), psi = 90° (eje polar norte, beta > 0), psi = 0° (lado retrogrado, alpha > 0)
    r0_wh = 3.0 * math.sqrt(3.0)
    J_wh = 0.94 * r0_wh * 0.35
    dPhi_wh = 0.0

    def measure_teo_ray_direction(inc_deg: float, psi_deg: float, label: str) -> dict:
        th_r = math.radians(inc_deg)
        psi_r = math.radians(psi_deg)
        dx, dy = math.cos(psi_r), math.sin(psi_r)
        # Primero encontrar centroide horizontal de captura/transmision en beta = 0
        # Lado izquierdo (alpha < 0):
        lo, hi = 0.0, -9.0
        for _ in range(52):
            mid = 0.5 * (lo + hi)
            if eval_teo(r0_wh, J_wh, dPhi_wh, th_r, mid, 0.0)[0] == 1:
                lo = mid
            else:
                hi = mid
        a_left = 0.5 * (lo + hi)
        lo, hi = 0.0, 9.0
        for _ in range(52):
            mid = 0.5 * (lo + hi)
            if eval_teo(r0_wh, J_wh, dPhi_wh, th_r, mid, 0.0)[0] == 1:
                lo = mid
            else:
                hi = mid
        a_right = 0.5 * (lo + hi)
        cx = 0.5 * (a_left + a_right)

        # Bisectar rho_crit exacto a lo largo de (cx + rho*dx, rho*dy)
        lo, hi = 0.0, 9.0
        for _ in range(56):
            mid = 0.5 * (lo + hi)
            if eval_teo(r0_wh, J_wh, dPhi_wh, th_r, cx + mid * dx, mid * dy)[0] == 1:
                lo = mid
            else:
                hi = mid
        rho_crit = 0.5 * (lo + hi)

        # Barrer log10(|rho - rho_crit|) de 1e-1 a 1e-6 para localizar los saltos exactos de cruces ecuatoriales
        # tanto en la rama REFLEJADA (rho = rho_crit + delta, ell -> +inf) como TRANSMITIDA (rho = rho_crit - delta, ell -> -inf)
        def find_subring_edges(sign: float) -> list[float]:
            # sign = +1.0 (reflejada exterior) o -1.0 (transmitida interior por la garganta a ell < 0)
            # Muestreo denso en log-espacio de delta = |rho - rho_crit|
            deltas = np.geomspace(0.45 * rho_crit, 2e-6 * rho_crit, 360)
            vals = []
            for dlt in deltas:
                rho = rho_crit + sign * float(dlt)
                tr, crR, crL, fcos, _ = eval_teo(r0_wh, J_wh, dPhi_wh, th_r, cx + rho * dx, rho * dy)
                tot_cr = crR + crL
                vals.append((float(dlt), tot_cr, fcos))
            # Cada vez que tot_cr aumenta al disminuir delta (o fcos cruza 0), refinamos el borde por biseccion!
            edges: dict[int, float] = {}
            for i in range(len(vals) - 1):
                d_hi, c_hi, fc_hi = vals[i]
                d_lo, c_lo, fc_lo = vals[i + 1]
                if c_lo > c_hi and c_lo not in edges and 1 <= c_lo <= 5:
                    # Biseccion de cambio de conteo tot_cr >= c_lo
                    target_c = c_lo
                    a_d, b_d = d_lo, d_hi
                    for _ in range(46):
                        m_d = 0.5 * (a_d + b_d)
                        rho_m = rho_crit + sign * m_d
                        _, rR, rL, _, _ = eval_teo(r0_wh, J_wh, dPhi_wh, th_r, cx + rho_m * dx, rho_m * dy)
                        if (rR + rL) >= target_c:
                            a_d = m_d
                        else:
                            b_d = m_d
                    edges[target_c] = 0.5 * (a_d + b_d)
            # Devolver lista ordenada de eps_k = |rho_k - rho_crit| / rho_crit para los primeros bordes consecutivos
            ks = sorted(edges.keys())
            return [(k, edges[k] / rho_crit) for k in ks]

        refl_edges = find_subring_edges(+1.0)
        tran_edges = find_subring_edges(-1.0)

        def ratios(ed: list[tuple[int, float]]):
            out = []
            for i in range(len(ed) - 1):
                if ed[i + 1][0] == ed[i][0] + 1:
                    r = ed[i + 1][1] / ed[i][1]
                    out.append({
                        "transition": f"n={ed[i][0]}->{ed[i+1][0]}",
                        "ratio": r,
                        "diff_vs_exp_neg_pi_pct": 100.0 * (r / math.exp(-math.pi) - 1.0),
                    })
            return out

        rr = ratios(refl_edges)
        tr_r = ratios(tran_edges)
        return {
            "inc_deg": inc_deg,
            "psi_deg": psi_deg,
            "direction": label,
            "shadow_centroid_alpha": cx,
            "rho_crit": rho_crit,
            "reflected_eps": [{"n_crossings": k, "eps": e} for k, e in refl_edges],
            "transmitted_eps": [{"n_crossings": k, "eps": e} for k, e in tran_edges],
            "reflected_ratios": rr,
            "transmitted_ratios": tr_r,
        }

    teo_3d_cases = []
    for inc in (17.0, 76.0):
        for psi, lbl in ((180.0, "progrado (-alpha)"), (90.0, "polar norte (+beta)"), (0.0, "retrogrado (+alpha)")):
            teo_3d_cases.append(measure_teo_ray_direction(inc, psi, lbl))

    # Tambien medir biseccion directa 3D de subanillos en Kerr (a=0.94, inc=76°) en polar norte vs retrogrado
    def measure_kerr_subrings_3d(inc_deg: float, psi_deg: float, label: str) -> dict:
        bc = kerr_shadows[f"{inc_deg:.1f}deg"]
        cx = bc["centroid_alpha"]
        th_r = math.radians(inc_deg)
        psi_r = math.radians(psi_deg)
        dx, dy = math.cos(psi_r), math.sin(psi_r)
        lo, hi = 0.0, 8.5
        for _ in range(54):
            mid = 0.5 * (lo + hi)
            if eval_kerr(0.94, th_r, cx + mid * dx, mid * dy)[0] == 1:
                lo = mid
            else:
                hi = mid
        rho_crit = 0.5 * (lo + hi)
        deltas = np.geomspace(0.40 * rho_crit, 2e-5 * rho_crit, 320)
        vals = []
        for dlt in deltas:
            rho = rho_crit + float(dlt)
            cap, cr, fcos, _ = eval_kerr(0.94, th_r, cx + rho * dx, rho * dy)
            vals.append((float(dlt), cr, cap))
        edges: dict[int, float] = {}
        for i in range(len(vals) - 1):
            d_hi, c_hi, cap_hi = vals[i]
            d_lo, c_lo, cap_lo = vals[i + 1]
            if cap_hi == 0 and cap_lo == 0 and c_lo > c_hi and c_lo not in edges and 1 <= c_lo <= 4:
                target_c = c_lo
                a_d, b_d = d_lo, d_hi
                for _ in range(44):
                    m_d = 0.5 * (a_d + b_d)
                    rho_m = rho_crit + m_d
                    cap_m, cr_m, _, _ = eval_kerr(0.94, th_r, cx + rho_m * dx, rho_m * dy)
                    if cap_m == 0 and cr_m >= target_c:
                        a_d = m_d
                    else:
                        b_d = m_d
                edges[target_c] = 0.5 * (a_d + b_d)
        ks = sorted(edges.keys())
        ed = [(k, edges[k] / rho_crit) for k in ks]
        rats = []
        for i in range(len(ed) - 1):
            if ed[i + 1][0] == ed[i][0] + 1:
                rats.append({
                    "transition": f"n={ed[i][0]}->{ed[i+1][0]}",
                    "ratio": ed[i + 1][1] / ed[i][1],
                })
        return {
            "inc_deg": inc_deg,
            "psi_deg": psi_deg,
            "direction": label,
            "rho_crit": rho_crit,
            "reflected_eps": [{"n_crossings": k, "eps": e} for k, e in ed],
            "reflected_ratios": rats,
        }

    kerr_3d_subrings = [
        measure_kerr_subrings_3d(76.0, 180.0, "progrado (-alpha)"),
        measure_kerr_subrings_3d(76.0, 90.0, "polar norte (+beta)"),
        measure_kerr_subrings_3d(76.0, 0.0, "retrogrado (+alpha)"),
    ]

    report = {
        "exp_neg_pi_reference": math.exp(-math.pi),
        "zamo_throat_audit": zamo_audit,
        "kerr_3d_shadow_by_inclination": kerr_shadows,
        "kerr_3d_subrings_inc76": kerr_3d_subrings,
        "teo_3d_spinning_subrings": teo_3d_cases,
    }
    out_path = ROOT / "evidencia" / "subrings_3d_kerr_teo.json"
    out_path.write_text(json.dumps(report, indent=2), encoding="utf-8")
    print("ZAMO audit:", json.dumps(zamo_audit))
    for k, v in kerr_shadows.items():
        print(
            f"Kerr 3D {k}: D_horiz={v['D_horiz']:.4f}M ({v['D_horiz_delta_pct_vs_6sqrt3']:+.2f}%), "
            f"D_vert_max={v['D_vert_max']:.4f}M ({v['D_vert_max_delta_pct_vs_6sqrt3']:+.2f}%), "
            f"e^-gamma(pro/pol/ret)={v['exp_neg_gamma_pro']:.5f}/{v['exp_neg_gamma_polar']:.5f}/{v['exp_neg_gamma_retro']:.5f}"
        )
    for c in teo_3d_cases:
        r_last = c["reflected_ratios"][-1] if c["reflected_ratios"] else None
        t_last = c["transmitted_ratios"][-1] if c["transmitted_ratios"] else None
        print(
            f"Teo 3D inc={c['inc_deg']}° {c['direction']}: rho_c={c['rho_crit']:.4f} | "
            f"refl={r_last} | trans={t_last}"
        )


if __name__ == "__main__":
    main()
