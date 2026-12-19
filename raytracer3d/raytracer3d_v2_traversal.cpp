// Trazador de Rayos 3D Relativista v2:
// - Vuelo continuo de camara a traves de la garganta rotante de Teo (ell_cam con signo +24 -> 0 -> -24, tetrada ZAMO exacta H=0)
// - Comparativa 3D Kerr (a/M = 0.94) vs Agujero de Gusano Rotante de Teo / Ellis-Bronnikov
// - Medidor 3D de alta precision (RK4 paso fino + biseccion 60 bits) de diametros polar/ecuatorial y subanillos n=1..4 fuera del ecuador.

#include <cmath>
#include <cstdint>
#include <algorithm>
#include <atomic>
#include <thread>
#include <vector>

#if defined(_WIN32)
#define EXPORT extern "C" __declspec(dllexport)
#else
#define EXPORT extern "C"
#endif

namespace rt3dv2 {

constexpr double PI = 3.14159265358979323846;
constexpr double TWO_PI = 2.0 * PI;

inline double clampd(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

inline double smoothstep(double e0, double e1, double x) {
    double t = clampd((x - e0) / (e1 - e0), 0.0, 1.0);
    return t * t * (3.0 - 2.0 * t);
}

inline void wavelength_to_linear_rgb(double lam, double& R, double& G, double& B) {
    if (lam < 360.0 || lam > 800.0) { R = G = B = 0.0; return; }
    auto g = [](double x, double mu, double s1, double s2) {
        double d = (x - mu) * (x < mu ? s1 : s2);
        return std::exp(-0.5 * d * d);
    };
    double X = 1.056 * g(lam, 599.8, 0.0264, 0.0323)
             + 0.362 * g(lam, 442.0, 0.0624, 0.0374)
             - 0.065 * g(lam, 501.1, 0.0490, 0.0382);
    double Y = 0.821 * g(lam, 568.8, 0.0213, 0.0247)
             + 0.286 * g(lam, 530.9, 0.0613, 0.0322);
    double Z = 1.217 * g(lam, 437.0, 0.0845, 0.0278)
             + 0.681 * g(lam, 459.0, 0.0385, 0.0725);
    R = std::max(0.0,  3.2406 * X - 1.5372 * Y - 0.4986 * Z);
    G = std::max(0.0, -0.9689 * X + 1.8758 * Y + 0.0415 * Z);
    B = std::max(0.0,  0.0557 * X - 0.2040 * Y + 1.0570 * Z);
}

inline double hash2(int ix, int iy, uint32_t seed) {
    uint32_t h = (uint32_t(ix) * 0x9e3779b9u) ^ (uint32_t(iy) * 0x85ebca6bu) ^ seed;
    h ^= h >> 16; h *= 0x7feb352du; h ^= h >> 15; h *= 0x846ca68bu; h ^= h >> 16;
    return double(h & 0xffffffu) / double(0xffffffu);
}

inline double vnoise(double u, double v, int period_u, uint32_t seed) {
    double fu = std::floor(u), fv = std::floor(v);
    int i0 = ((int(fu) % period_u) + period_u) % period_u;
    int i1 = (i0 + 1) % period_u;
    int j0 = int(fv), j1 = j0 + 1;
    double su = u - fu, sv = v - fv;
    su = su * su * (3.0 - 2.0 * su);
    sv = sv * sv * (3.0 - 2.0 * sv);
    double a = hash2(i0, j0, seed) * (1.0 - su) + hash2(i1, j0, seed) * su;
    double b = hash2(i0, j1, seed) * (1.0 - su) + hash2(i1, j1, seed) * su;
    return a * (1.0 - sv) + b * sv;
}

inline double disk_emissivity(double r, double phi, double time_s, double r_in, double r_out, bool other_side) {
    if (r <= r_in || r >= r_out) return 0.0;
    double omega = (other_side ? -1.0 : 1.0) / std::pow(r, 1.5);
    double ang = phi - 20.0 * omega * time_s;
    double u = (ang / TWO_PI - std::floor(ang / TWO_PI));
    uint32_t s_base = other_side ? 4242u : 1337u;
    double n1 = vnoise(u * 12.0, r * 0.9, 12, s_base);
    double n2 = vnoise(u * 28.0 + 0.2 * n1, r * 2.1, 28, s_base + 19u);
    double spiral = 0.5 + 0.5 * std::cos(2.0 * ang + (other_side ? -2.4 : 2.1) * std::log(r / r_in) + 1.2 * n1);
    double radial = smoothstep(r_in, r_in + 0.65, r) * std::exp(-0.20 * (r - r_in)) * smoothstep(r_out, r_out - 5.5, r);
    double asym = other_side ? (0.55 + 0.75 * (0.5 - 0.5 * std::sin(phi))) : 1.0;
    return radial * (0.30 + 0.75 * spiral + 0.45 * n2) * asym;
}

inline void hash3_u32(int ix, int iy, int iz, uint32_t seed,
                      uint32_t& h0, uint32_t& h1, uint32_t& h2, uint32_t& h3) {
    uint32_t h = (uint32_t(ix) * 0x9e3779b9u) ^ (uint32_t(iy) * 0x85ebca6bu) ^ (uint32_t(iz) * 0xc2b2ae35u) ^ seed;
    auto mix = [](uint32_t x) {
        x ^= x >> 16; x *= 0x7feb352du; x ^= x >> 15; x *= 0x846ca68bu; x ^= x >> 16;
        return x;
    };
    h0 = mix(h);
    h1 = mix(h0 ^ 0x27d4eb2du);
    h2 = mix(h1 ^ 0x165667b1u);
    h3 = mix(h2 ^ 0xd3a2646cu);
}

inline void eval_star_layer_3d(double dx, double dy, double dz, double scale, uint32_t seed,
                               uint32_t thresh16, double sigma_ang, double gain,
                               double& sr, double& sg, double& sb) {
    double px = dx * scale, py = dy * scale, pz = dz * scale;
    int ix = int(std::floor(px)), iy = int(std::floor(py)), iz = int(std::floor(pz));
    uint32_t h0, h1, h2, h3;
    hash3_u32(ix, iy, iz, seed, h0, h1, h2, h3);
    if ((h0 & 0xffffu) < thresh16) return;

    constexpr double INV24 = 1.0 / double(0xffffffu);
    double cx = double(ix) + 0.22 + 0.56 * double(h1 & 0xffffffu) * INV24;
    double cy = double(iy) + 0.22 + 0.56 * double(h2 & 0xffffffu) * INV24;
    double cz = double(iz) + 0.22 + 0.56 * double(h3 & 0xffffffu) * INV24;
    double inv_len = 1.0 / std::sqrt(cx * cx + cy * cy + cz * cz + 1e-18);
    double nx = cx * inv_len, ny = cy * inv_len, nz = cz * inv_len;

    double ddx = dx - nx, ddy = dy - ny, ddz = dz - nz;
    double d2 = ddx * ddx + ddy * ddy + ddz * ddz;
    double inv_2sig2 = 0.5 / (sigma_ang * sigma_ang);
    if (d2 * inv_2sig2 > 9.5) return;

    double mag_u = double((h0 >> 16) & 0xffffu) / 65535.0;
    double lum = gain * (0.35 + 1.15 * mag_u * mag_u) * std::exp(-d2 * inv_2sig2);
    double tint = double((h1 >> 16) & 0xffu) / 255.0; // 0 = azul-blanco, 1 = calido-oro
    sr += lum * (0.84 + 0.26 * tint);
    sg += lum * (0.93 + 0.05 * tint);
    sb += lum * (1.10 - 0.28 * tint);
}

inline void sky_background_vec3(double dx, double dy, double dz, bool other_side,
                                double& sr, double& sg, double& sb) {
    double band = std::exp(-12.0 * dz * dz);
    if (!other_side) {
        sr = 0.008 + 0.022 * band;
        sg = 0.010 + 0.019 * band;
        sb = 0.019 + 0.035 * band;
        eval_star_layer_3d(dx, dy, dz, 34.0, 7001u, 60200u, 0.00160, 1.35, sr, sg, sb);
        eval_star_layer_3d(dx, dy, dz, 76.0, 7919u, 55800u, 0.00105, 0.78, sr, sg, sb);
    } else {
        double swirl = 0.5 + 0.5 * ((dx * dx - dy * dy) * 0.7 + 0.6 * dx * dz);
        sr = 0.008 + 0.024 * band * swirl;
        sg = 0.032 + 0.105 * band * (0.4 + 0.6 * swirl);
        sb = 0.036 + 0.098 * band;
        eval_star_layer_3d(dx, dy, dz, 34.0, 9001u, 59600u, 0.00160, 1.30, sr, sg, sb);
        eval_star_layer_3d(dx, dy, dz, 76.0, 9973u, 55200u, 0.00105, 0.78, sr, sg, sb);
    }
}

inline void sky_background(double theta, double phi, bool other_side, double& sr, double& sg, double& sb) {
    double st = std::sin(theta), ct = std::cos(theta);
    double dx = st * std::cos(phi);
    double dy = st * std::sin(phi);
    double dz = ct;
    sky_background_vec3(dx, dy, dz, other_side, sr, sg, sb);
}

// 1. KERR 3D EN TIEMPO DE MINO
struct KerrState {
    double r, th, ph, pr, pth;
};

inline double kerr_hamiltonian(const KerrState& s, double a, double Lz) {
    double r2 = s.r * s.r, a2 = a * a;
    double D = r2 - 2.0 * s.r + a2;
    double st = std::max(1e-8, std::sin(s.th));
    double s2 = st * st;
    double f = (r2 + a2) - a * Lz;
    double gth = Lz - a * s2;
    return 0.5 * (D * s.pr * s.pr + s.pth * s.pth - (f * f) / D + (gth * gth) / s2);
}

inline KerrState kerr_rhs(const KerrState& s, double a, double Lz) {
    double r2 = s.r * s.r, a2 = a * a;
    double D = r2 - 2.0 * s.r + a2;
    double st = std::max(1e-8, std::sin(s.th));
    double ct = std::cos(s.th);
    double s2 = st * st;
    double f = (r2 + a2) - a * Lz;
    double gth = Lz - a * s2;

    KerrState d;
    d.r = D * s.pr;
    d.th = s.pth;
    d.ph = (a * f) / D + gth / s2;
    d.pr = -(s.r - 1.0) * s.pr * s.pr + (2.0 * s.r * f) / D - ((s.r - 1.0) * f * f) / (D * D);
    d.pth = (ct / (s2 * st)) * (Lz * Lz - a2 * s2 * s2);
    return d;
}

inline void kerr_step_rk4(KerrState& y, double a, double Lz, double h) {
    auto add = [](const KerrState& u, const KerrState& k, double c) -> KerrState {
        return {u.r + c * k.r, u.th + c * k.th, u.ph + c * k.ph, u.pr + c * k.pr, u.pth + c * k.pth};
    };
    KerrState k1 = kerr_rhs(y, a, Lz);
    KerrState k2 = kerr_rhs(add(y, k1, 0.5 * h), a, Lz);
    KerrState k3 = kerr_rhs(add(y, k2, 0.5 * h), a, Lz);
    KerrState k4 = kerr_rhs(add(y, k3, h), a, Lz);
    y.r   += (h / 6.0) * (k1.r   + 2.0 * k2.r   + 2.0 * k3.r   + k4.r);
    y.th  += (h / 6.0) * (k1.th  + 2.0 * k2.th  + 2.0 * k3.th  + k4.th);
    y.ph  += (h / 6.0) * (k1.ph  + 2.0 * k2.ph  + 2.0 * k3.ph  + k4.ph);
    y.pr  += (h / 6.0) * (k1.pr  + 2.0 * k2.pr  + 2.0 * k3.pr  + k4.pr);
    y.pth += (h / 6.0) * (k1.pth + 2.0 * k2.pth + 2.0 * k3.pth + k4.pth);
}

// 2. AGUJERO DE GUSANO ROTANTE DE TEO / ELLIS-BRONNIKOV 3D
struct WormState {
    double ell, th, ph, pell, pth;
};

inline void worm_potentials(double ell, double r0, double J_spin, double dPhi,
                            double& N, double& dN, double& om, double& dom) {
    double R2 = ell * ell + r0 * r0;
    double R = std::sqrt(R2);
    double th = std::tanh(ell / r0);
    double sech2 = 1.0 - th * th;
    double phi = 0.5 * dPhi * (1.0 + th);
    double dphi = (0.5 * dPhi / r0) * sech2;
    N = std::exp(phi);
    dN = N * dphi;
    om = (2.0 * J_spin) / (R2 * R);
    dom = (-6.0 * J_spin * ell) / (R2 * R2 * R);
}

inline double worm_hamiltonian(const WormState& s, double r0, double J_spin, double dPhi, double Lz) {
    double R2 = s.ell * s.ell + r0 * r0;
    double st = std::max(1e-8, std::sin(s.th));
    double N, dN, om, dom;
    worm_potentials(s.ell, r0, J_spin, dPhi, N, dN, om, dom);
    double E_eff = 1.0 - om * Lz;
    return 0.5 * (-(E_eff * E_eff) / (N * N) + s.pell * s.pell + (s.pth * s.pth + (Lz * Lz) / (st * st)) / R2);
}

inline WormState worm_rhs(const WormState& s, double r0, double J_spin, double dPhi, double Lz) {
    double R2 = s.ell * s.ell + r0 * r0;
    double st = std::max(1e-8, std::sin(s.th));
    double ct = std::cos(s.th);
    double s2 = st * st;
    double N, dN, om, dom;
    worm_potentials(s.ell, r0, J_spin, dPhi, N, dN, om, dom);
    double E_eff = 1.0 - om * Lz;
    double dUt = (E_eff * dom * Lz * N + E_eff * E_eff * dN) / (N * N * N);

    WormState d;
    d.ell = s.pell;
    d.th = s.pth / R2;
    d.ph = Lz / (R2 * s2) + (om * E_eff) / (N * N);
    d.pell = (s.ell * (s.pth * s.pth + (Lz * Lz) / s2)) / (R2 * R2) - dUt;
    d.pth = (Lz * Lz * ct) / (R2 * s2 * st);
    return d;
}

inline void worm_step_rk4(WormState& y, double r0, double J_spin, double dPhi, double Lz, double h) {
    auto add = [](const WormState& u, const WormState& k, double c) -> WormState {
        return {u.ell + c * k.ell, u.th + c * k.th, u.ph + c * k.ph, u.pell + c * k.pell, u.pth + c * k.pth};
    };
    WormState k1 = worm_rhs(y, r0, J_spin, dPhi, Lz);
    WormState k2 = worm_rhs(add(y, k1, 0.5 * h), r0, J_spin, dPhi, Lz);
    WormState k3 = worm_rhs(add(y, k2, 0.5 * h), r0, J_spin, dPhi, Lz);
    WormState k4 = worm_rhs(add(y, k3, h), r0, J_spin, dPhi, Lz);
    y.ell  += (h / 6.0) * (k1.ell  + 2.0 * k2.ell  + 2.0 * k3.ell  + k4.ell);
    y.th   += (h / 6.0) * (k1.th   + 2.0 * k2.th   + 2.0 * k3.th   + k4.th);
    y.ph   += (h / 6.0) * (k1.ph   + 2.0 * k2.ph   + 2.0 * k3.ph   + k4.ph);
    y.pell += (h / 6.0) * (k1.pell + 2.0 * k2.pell + 2.0 * k3.pell + k4.pell);
    y.pth  += (h / 6.0) * (k1.pth  + 2.0 * k2.pth  + 2.0 * k3.pth  + k4.pth);
}

struct RenderParamsV2 {
    int width;
    int height;
    int mode;            // 0 = Kerr BH, 1 = Wormhole, 2 = Split 50/50
    int color_mode;      // 0 = Arcoiris CIE 1931 (590+532nm), 1 = Mapa de Subanillos/Origen
    int use_signed_ell;  // 0 = usar cam_r estandar (ell0 > 0), 1 = usar cam_ell con signo (-30..+30)
    double cam_r;        // Distancia radial cuando use_signed_ell == 0
    double cam_ell;      // Coordenada firmada ell_cam cuando use_signed_ell == 1
    double cam_inc;      // Inclinacion [rad]
    double cam_az;       // Azimut [rad]
    double cam_yaw;      // Giro horizontal local de mirada [rad] (0 = hacia -e_ell, PI = mirar atras hacia +e_ell)
    double fov_y;        // FOV vertical [rad]
    double spin_a;       // Spin a/M en Kerr [0..0.99] o factor giro en Teo
    double r0_throat;    // Radio garganta (ej. 3*sqrt(3))
    double q_other;      // Escala de intensidad del disco del otro lado
    double dPhi;         // Salto de potencial gravitatorio entre universos
    double time_s;       // Tiempo animacion [s]
};

inline void accumulate_crossing(double r_hit, double phi_hit, double Lz, double spin_a,
                                double q_scale, bool other_side, double N_ratio, int color_mode,
                                int order_n, double time_s, double r_in,
                                double& acc_R, double& acc_G, double& acc_B) {
    double em = disk_emissivity(r_hit, phi_hit, time_s, r_in, 23.0, other_side);
    if (em <= 1e-6) return;
    double om_k = (other_side ? -1.0 : 1.0) / (std::pow(r_hit, 1.5) + (other_side ? -spin_a : spin_a));
    double grav = other_side ? (N_ratio * std::sqrt(clampd(1.0 - 1.0 / r_hit, 0.25, 1.0)))
                             : std::sqrt(clampd(1.0 - 3.0 / r_hit, 0.08, 1.0));
    double denom = std::max(0.22, 1.0 - om_k * Lz);
    double g = clampd(grav / denom, 0.25, 2.45);
    double intensity = q_scale * em * g * g * g;

    if (color_mode == 0) {
        double lam_em = other_side ? 532.0 : 590.0;
        double lam_obs = lam_em / g;
        double cR, cG, cB;
        wavelength_to_linear_rgb(lam_obs, cR, cG, cB);
        double wR = other_side ? 0.16 : 1.06;
        double wG = other_side ? 0.96 : 0.62;
        double wB = other_side ? 0.66 : 0.22;
        acc_R += intensity * (0.74 * cR + 0.34 * wR * g);
        acc_G += intensity * (0.74 * cG + 0.34 * wG * std::pow(g, 0.8));
        acc_B += intensity * (0.74 * cB + 0.34 * wB * std::pow(g, 1.3));
    } else {
        if (other_side) {
            if (order_n == 0) {
                acc_R += intensity * 0.10; acc_G += intensity * 1.15; acc_B += intensity * 0.52;
            } else {
                acc_R += intensity * 0.32; acc_G += intensity * 1.35; acc_B += intensity * 0.95;
            }
        } else if (order_n == 0) {
            acc_R += intensity * 1.12; acc_G += intensity * 0.58; acc_B += intensity * 0.12;
        } else {
            acc_R += intensity * 0.85; acc_G += intensity * 0.96; acc_B += intensity * 1.28;
        }
    }
}

struct WormRadialSample {
    double inv_R2;
    double inv_R4;
    double N;
    double dN_over_N3;
    double om;
    double om_over_N2;
    double dom_over_N2;
};

struct FramePrecomp {
    double aspect;
    double tan_half;
    double cy, syaw;
    double st0, ct0;
    double sph0, cph0;
    // Kerr precomputed constants
    double a;
    double r_plus;
    double r_pro_cap;
    double r_in_kerr;
    double r_esc_kerr;
    double D0, sqrt_Sig0, metric_t;
    // Wormhole precomputed constants & 1D radial table
    double r0_wh, J_wh, ell0_wh, R0_wh, N_cam_wh, om_cam_wh;
    double r_in_wh, ell_esc_wh;
    double tab_ell_min, tab_inv_dell;
    int tab_n;
    std::vector<WormRadialSample> tab;

    inline WormRadialSample sample_worm(double ell) const {
        double pos = (ell - tab_ell_min) * tab_inv_dell;
        if (pos <= 0.0) return tab[0];
        if (pos >= double(tab_n - 1)) return tab[tab_n - 1];
        int idx = int(pos);
        double f = pos - double(idx);
        const WormRadialSample& A = tab[idx];
        const WormRadialSample& B = tab[idx + 1];
        return {
            A.inv_R2 + f * (B.inv_R2 - A.inv_R2),
            A.inv_R4 + f * (B.inv_R4 - A.inv_R4),
            A.N + f * (B.N - A.N),
            A.dN_over_N3 + f * (B.dN_over_N3 - A.dN_over_N3),
            A.om + f * (B.om - A.om),
            A.om_over_N2 + f * (B.om_over_N2 - A.om_over_N2),
            A.dom_over_N2 + f * (B.dom_over_N2 - A.dom_over_N2),
        };
    }
};

struct KerrFastState {
    double r, u, ph, pr, v;
};

inline KerrFastState kerr_fast_rhs(const KerrFastState& s, double a, double a2, double Lz, double B_carter) {
    double r2 = s.r * s.r;
    double D = r2 - 2.0 * s.r + a2;
    double u2 = s.u * s.u;
    double s2 = std::max(1e-7, 1.0 - u2);
    double f = (r2 + a2) - a * Lz;
    return {
        D * s.pr,
        s.v,
        (a * f) / D + Lz / s2 - a,
        -(s.r - 1.0) * s.pr * s.pr + (2.0 * s.r * f - ((s.r - 1.0) * f * f) / D) / D,
        -s.u * (B_carter + 2.0 * a2 * u2),
    };
}

inline void kerr_fast_step_rk4(KerrFastState& y, double a, double a2, double Lz, double B_carter, double h) {
    auto add = [](const KerrFastState& q, const KerrFastState& k, double c) -> KerrFastState {
        return {q.r + c * k.r, q.u + c * k.u, q.ph + c * k.ph, q.pr + c * k.pr, q.v + c * k.v};
    };
    KerrFastState k1 = kerr_fast_rhs(y, a, a2, Lz, B_carter);
    KerrFastState k2 = kerr_fast_rhs(add(y, k1, 0.5 * h), a, a2, Lz, B_carter);
    KerrFastState k3 = kerr_fast_rhs(add(y, k2, 0.5 * h), a, a2, Lz, B_carter);
    KerrFastState k4 = kerr_fast_rhs(add(y, k3, h), a, a2, Lz, B_carter);
    double h6 = h * (1.0 / 6.0);
    y.r  += h6 * (k1.r  + 2.0 * (k2.r  + k3.r)  + k4.r);
    y.u  += h6 * (k1.u  + 2.0 * (k2.u  + k3.u)  + k4.u);
    y.ph += h6 * (k1.ph + 2.0 * (k2.ph + k3.ph) + k4.ph);
    y.pr += h6 * (k1.pr + 2.0 * (k2.pr + k3.pr) + k4.pr);
    y.v  += h6 * (k1.v  + 2.0 * (k2.v  + k3.v)  + k4.v);
}

struct WormFastState {
    double ell, pell, psi, phid;
};

inline WormFastState worm_fast_rhs(const WormFastState& s, const FramePrecomp& F, double L, double L2, double Lz) {
    WormRadialSample w = F.sample_worm(s.ell);
    double E_eff = 1.0 - w.om * Lz;
    double dUt = E_eff * (w.dom_over_N2 * Lz + E_eff * w.dN_over_N3);
    return {
        s.pell,
        s.ell * L2 * w.inv_R4 - dUt,
        L * w.inv_R2,
        w.om_over_N2 * E_eff,
    };
}

inline void worm_fast_step_rk4(WormFastState& y, const FramePrecomp& F, double L, double L2, double Lz, double h) {
    auto add = [](const WormFastState& u, const WormFastState& k, double c) -> WormFastState {
        return {u.ell + c * k.ell, u.pell + c * k.pell, u.psi + c * k.psi, u.phid + c * k.phid};
    };
    WormFastState k1 = worm_fast_rhs(y, F, L, L2, Lz);
    WormFastState k2 = worm_fast_rhs(add(y, k1, 0.5 * h), F, L, L2, Lz);
    WormFastState k3 = worm_fast_rhs(add(y, k2, 0.5 * h), F, L, L2, Lz);
    WormFastState k4 = worm_fast_rhs(add(y, k3, h), F, L, L2, Lz);
    double h6 = h * (1.0 / 6.0);
    y.ell  += h6 * (k1.ell  + 2.0 * (k2.ell  + k3.ell)  + k4.ell);
    y.pell += h6 * (k1.pell + 2.0 * (k2.pell + k3.pell) + k4.pell);
    y.psi  += h6 * (k1.psi  + 2.0 * (k2.psi  + k3.psi)  + k4.psi);
    y.phid += h6 * (k1.phid + 2.0 * (k2.phid + k3.phid) + k4.phid);
}

inline FramePrecomp build_frame_precomp(const RenderParamsV2& P) {
    FramePrecomp F{};
    F.aspect = double(P.width) / double(P.height);
    F.tan_half = std::tan(0.5 * P.fov_y);
    F.cy = std::cos(P.cam_yaw);
    F.syaw = std::sin(P.cam_yaw);
    F.st0 = std::max(1e-6, std::sin(P.cam_inc));
    F.ct0 = std::cos(P.cam_inc);
    F.sph0 = std::sin(P.cam_az);
    F.cph0 = std::cos(P.cam_az);

    F.a = clampd(P.spin_a, 0.0, 0.99);
    F.r_plus = 1.0 + std::sqrt(std::max(0.0, 1.0 - F.a * F.a));
    double r_pro = 2.0 * (1.0 + std::cos((2.0 / 3.0) * std::acos(-F.a)));
    F.r_pro_cap = std::max(F.r_plus * 1.015, std::min(r_pro * 0.992, 2.95));
    double r_isco = 6.0;
    if (F.a > 0.01) {
        double Z1 = 1.0 + std::cbrt(1.0 - F.a * F.a) * (std::cbrt(1.0 + F.a) + std::cbrt(1.0 - F.a));
        double Z2 = std::sqrt(3.0 * F.a * F.a + Z1 * Z1);
        r_isco = 3.0 + Z2 - std::sqrt((3.0 - Z1) * (3.0 + Z1 + 2.0 * Z2));
    }
    F.r_in_kerr = std::max(3.2, r_isco);
    F.r_esc_kerr = std::max(36.0, P.cam_r * 1.35);
    F.D0 = P.cam_r * P.cam_r - 2.0 * P.cam_r + F.a * F.a;
    double Sig0 = P.cam_r * P.cam_r + F.a * F.a * F.ct0 * F.ct0;
    F.sqrt_Sig0 = std::sqrt(Sig0);
    F.metric_t = std::sqrt(F.D0 / Sig0);

    F.r0_wh = P.r0_throat;
    F.J_wh = P.spin_a * F.r0_wh * 0.35;
    F.ell0_wh = (P.use_signed_ell != 0)
              ? P.cam_ell
              : std::sqrt(std::max(1.0, P.cam_r * P.cam_r - F.r0_wh * F.r0_wh));
    F.R0_wh = std::sqrt(F.ell0_wh * F.ell0_wh + F.r0_wh * F.r0_wh);
    double dN_c, dom_c;
    worm_potentials(F.ell0_wh, F.r0_wh, F.J_wh, P.dPhi, F.N_cam_wh, dN_c, F.om_cam_wh, dom_c);
    F.r_in_wh = std::max(6.0, F.r0_wh * 1.12);
    F.ell_esc_wh = std::max(38.0, std::abs(F.ell0_wh) * 1.35);

    if (P.mode == 1 || P.mode == 2) {
        double max_e = F.ell_esc_wh + 6.0;
        F.tab_n = 16385;
        F.tab_ell_min = -max_e;
        double dell = (2.0 * max_e) / double(F.tab_n - 1);
        F.tab_inv_dell = 1.0 / dell;
        F.tab.resize(F.tab_n);
        for (int i = 0; i < F.tab_n; ++i) {
            double el = F.tab_ell_min + double(i) * dell;
            double R2 = el * el + F.r0_wh * F.r0_wh;
            double Nv, dNv, omv, domv;
            worm_potentials(el, F.r0_wh, F.J_wh, P.dPhi, Nv, dNv, omv, domv);
            double inv_N2 = 1.0 / (Nv * Nv);
            F.tab[i] = {
                1.0 / R2,
                1.0 / (R2 * R2),
                Nv,
                dNv * inv_N2 / Nv,
                omv,
                omv * inv_N2,
                domv * inv_N2,
            };
        }
    }
    return F;
}

inline void trace_pixel_v2(int px, int py, const RenderParamsV2& P, const FramePrecomp& F, uint8_t* out_rgb) {
    double sx = ((2.0 * (px + 0.5) / double(P.width)) - 1.0) * F.aspect * F.tan_half;
    double sy = (1.0 - (2.0 * (py + 0.5) / double(P.height))) * F.tan_half;

    double inv_n = 1.0 / std::sqrt(1.0 + sx * sx + sy * sy);
    double vx = sx * inv_n;
    double vy = sy * inv_n;
    double vz = 1.0 * inv_n;

    double fwd_c   = vz * F.cy - vx * F.syaw;
    double right_c = vz * F.syaw + vx * F.cy;

    double n_r  = -fwd_c;
    double n_th = -vy;
    double n_ph = -right_c;

    int eff_mode = P.mode;
    if (P.mode == 2) {
        eff_mode = (px < P.width / 2) ? 0 : 1;
    }

    double acc_R = 0.0, acc_G = 0.0, acc_B = 0.0;

    if (eff_mode == 0) {
        double a = F.a;
        double a2 = a * a;
        double r0 = P.cam_r;
        double Lz = (r0 * F.st0 * n_ph) / F.metric_t;
        double pth = (F.sqrt_Sig0 * n_th) / F.metric_t;
        double f0 = (r0 * r0 + a2) - a * Lz;
        double gth0 = Lz - a * F.st0 * F.st0;
        double pr2 = ((f0 * f0) / F.D0 - pth * pth - (gth0 * gth0) / (F.st0 * F.st0)) / F.D0;
        double pr = (n_r < 0 ? -1.0 : 1.0) * std::sqrt(std::max(0.0, pr2));
        double eta = pth * pth + F.ct0 * F.ct0 * ((Lz * Lz) / (F.st0 * F.st0) - a2);
        double B_carter = eta + Lz * Lz - a2;

        KerrFastState y{r0, F.ct0, P.cam_az, pr, -F.st0 * pth};
        int crossings = 0;
        bool captured = false;
        for (int step = 0; step < 1400; ++step) {
            if (y.r <= F.r_plus * 1.015 || (y.r <= F.r_pro_cap && y.pr < 0.0)) { captured = true; break; }
            if (y.r > F.r_esc_kerr && y.pr > 0.0) break;
            double c_scale = (y.r > 23.2 && y.pr > 0.0) ? 0.080 : (y.r > 15.0 ? 0.058 : 0.042);
            double h = clampd(c_scale * (y.r - F.r_plus) / (y.r * y.r + 1.0), 0.00025, 0.045);
            if (y.r < 23.5 && std::abs(y.u) < 0.08) h = std::min(h, 0.009);
            double s2_cur = 1.0 - y.u * y.u;
            if (s2_cur < 0.015 && std::abs(Lz) > 1e-4) {
                h = std::min(h, std::max(0.00012, 0.018 * std::sqrt(std::max(0.0, s2_cur))));
            }

            KerrFastState prev = y;
            kerr_fast_step_rk4(y, a, a2, Lz, B_carter, h);
            if (y.u > 1.0)  { y.u = 2.0 - y.u;  y.v = -std::abs(y.v); y.ph += PI; }
            if (y.u < -1.0) { y.u = -2.0 - y.u; y.v =  std::abs(y.v); y.ph += PI; }

            if (prev.u * y.u <= 0.0 && crossings < 4) {
                double frac = std::abs(prev.u) / (std::abs(prev.u) + std::abs(y.u) + 1e-15);
                double r_hit = prev.r + frac * (y.r - prev.r);
                double ph_hit = prev.ph + frac * (y.ph - prev.ph);
                accumulate_crossing(r_hit, ph_hit, Lz, a, 1.0, false, 1.0, P.color_mode,
                                    crossings, P.time_s, F.r_in_kerr, acc_R, acc_G, acc_B);
                crossings++;
            }
        }
        if (!captured) {
            double uz = clampd(y.u, -1.0, 1.0);
            double st = std::sqrt(std::max(0.0, 1.0 - uz * uz));
            double sr, sg, sb;
            sky_background_vec3(st * std::cos(y.ph), st * std::sin(y.ph), uz, false, sr, sg, sb);
            acc_R += sr; acc_G += sg; acc_B += sb;
        }
    } else {
        // Integracion geodesica exacta de gran circulo en S^2 + RK4 radial 1D libre de singularidad polar:
        // Conserva L^2 = p_theta^2 + Lz^2 / sin^2(theta) a precision de maquina y detecta analiticamente theta = pi/2.
        double r0 = F.r0_wh;
        double r0_sq = r0 * r0;
        double ell0 = F.ell0_wh;
        double R0 = F.R0_wh;
        double zamo_denom = std::max(0.08, F.N_cam_wh + F.om_cam_wh * R0 * F.st0 * n_ph);
        double E_zamo = 1.0 / zamo_denom;
        double Lz   = E_zamo * R0 * F.st0 * n_ph;
        double pell = E_zamo * n_r;
        double n_ang = std::sqrt(n_th * n_th + n_ph * n_ph);
        double L    = E_zamo * R0 * n_ang;
        double L2   = L * L;

        // Base ortonormal en S^2 en la posicion de la camara (th0, ph0):
        double u0_x = F.st0 * F.cph0, u0_y = F.st0 * F.sph0, u0_z = F.ct0;
        double t0_x = 0.0, t0_y = 0.0, t0_z = 0.0;
        if (n_ang > 1e-12) {
            double inv_na = 1.0 / n_ang;
            double wt = n_th * inv_na, wp = n_ph * inv_na;
            // e_th = (ct0*cph0, ct0*sph0, -st0), e_ph = (-sph0, cph0, 0)
            t0_x = wt * (F.ct0 * F.cph0) - wp * F.sph0;
            t0_y = wt * (F.ct0 * F.sph0) + wp * F.cph0;
            t0_z = -wt * F.st0;
        }
        // cos(theta(psi)) = u0_z * cos(psi) + t0_z * sin(psi) = A_z * sin(psi + gamma0)
        double A_z = std::sqrt(u0_z * u0_z + t0_z * t0_z);
        double gamma0 = (A_z > 1e-9) ? std::atan2(u0_z, t0_z) : 0.0;
        constexpr double INV_PI = 1.0 / PI;

        WormFastState y{ell0, pell, 0.0, 0.0};
        int crossings_R = 0, crossings_L = 0;

        for (int step = 0; step < 900; ++step) {
            if (std::abs(y.ell) > F.ell_esc_wh && (y.ell * y.pell > 0.0)) break;
            double R = std::sqrt(y.ell * y.ell + r0_sq);
            double h = (R > 24.0 && (y.ell * y.pell > 0.0))
                     ? 0.65
                     : clampd(0.068 * R, 0.032, 0.52);

            WormFastState prev = y;
            worm_fast_step_rk4(y, F, L, L2, Lz, h);

            if (prev.ell * y.ell <= 0.0 && P.use_signed_ell != 0) {
                double ring_glow = std::exp(-3.5 * ((R - r0) / r0));
                acc_R += 0.025 * ring_glow;
                acc_G += 0.085 * ring_glow;
                acc_B += 0.095 * ring_glow;
            }

            if (A_z > 1e-9 && (crossings_R + crossings_L) < 6) {
                int k0 = int(std::floor((prev.psi + gamma0) * INV_PI));
                int k1 = int(std::floor((y.psi + gamma0) * INV_PI));
                if (k1 > k0) {
                    for (int kk = k0 + 1; kk <= k1 && (crossings_R + crossings_L) < 6; ++kk) {
                        double psi_hit = double(kk) * PI - gamma0;
                        double dpsi = std::max(1e-15, y.psi - prev.psi);
                        double frac = clampd((psi_hit - prev.psi) / dpsi, 0.0, 1.0);
                        double ell_hit = prev.ell + frac * (y.ell - prev.ell);
                        double R_hit = std::sqrt(ell_hit * ell_hit + r0_sq);
                        if (R_hit > F.r_in_wh && R_hit < 23.0) {
                            double phid_hit = prev.phid + frac * (y.phid - prev.phid);
                            double cp = std::cos(psi_hit), sp = std::sin(psi_hit);
                            double ux = cp * u0_x + sp * t0_x;
                            double uy = cp * u0_y + sp * t0_y;
                            double ph_hit = std::atan2(uy, ux) + phid_hit;
                            bool other = (ell_hit < 0.0);
                            if (!other && crossings_R < 4) {
                                accumulate_crossing(R_hit, ph_hit, Lz, P.spin_a, 1.0, false, 1.0, P.color_mode,
                                                    crossings_R, P.time_s, F.r_in_wh, acc_R, acc_G, acc_B);
                                crossings_R++;
                            } else if (other && P.q_other > 0.0 && crossings_L < 4) {
                                double N_em = F.sample_worm(ell_hit).N;
                                accumulate_crossing(R_hit, ph_hit, Lz, P.spin_a, P.q_other, true, N_em / F.N_cam_wh, P.color_mode,
                                                    crossings_L, P.time_s, F.r_in_wh, acc_R, acc_G, acc_B);
                                crossings_L++;
                            }
                        } else {
                            if (ell_hit >= 0.0) crossings_R++; else crossings_L++;
                        }
                    }
                }
            }
        }
        bool ended_other = (y.ell < 0.0);
        double cp = std::cos(y.psi), sp = std::sin(y.psi);
        double ux = cp * u0_x + sp * t0_x;
        double uy = cp * u0_y + sp * t0_y;
        double uz = cp * u0_z + sp * t0_z;
        double cd = std::cos(y.phid), sd = std::sin(y.phid);
        double dx = cd * ux - sd * uy;
        double dy = sd * ux + cd * uy;
        double sr, sg, sb;
        sky_background_vec3(dx, dy, uz, ended_other, sr, sg, sb);
        double q_sky = ended_other ? std::max(0.15, P.q_other) : 1.0;
        acc_R += q_sky * sr; acc_G += q_sky * sg; acc_B += q_sky * sb;
    }

    if (P.mode == 2 && std::abs(px - P.width / 2) <= 1) {
        acc_R = 0.85; acc_G = 0.85; acc_B = 0.90;
    }

    auto tonemap = [](double v) -> uint8_t {
        v = std::max(0.0, v * 1.45);
        double mapped = (v * (2.51 * v + 0.03)) / (v * (2.43 * v + 0.59) + 0.14);
        mapped = clampd(mapped, 0.0, 1.0);
        double srgb = (mapped <= 0.0031308) ? (12.92 * mapped) : (1.055 * std::pow(mapped, 1.0 / 2.4) - 0.055);
        return uint8_t(clampd(std::round(srgb * 255.0), 0.0, 255.0));
    };

    size_t idx = (size_t(py) * size_t(P.width) + size_t(px)) * 3;
    out_rgb[idx + 0] = tonemap(acc_R);
    out_rgb[idx + 1] = tonemap(acc_G);
    out_rgb[idx + 2] = tonemap(acc_B);
}

// ============================================================================
// 3. TRAZADOR DE RAYO UNICO 3D DE ALTA PRECISION PARA SUBANILLOS Y SOMBRA 3D
// ============================================================================
// Lanza un rayo desde coordenadas de pantalla asintoticas tipo Bardeen (alpha, beta)
// observadas desde r_start grande con inclinacion th_obs.
// Devuelve:
//   captured_or_transmitted: 1 si capturado en Kerr / transmitido a ell<0 en Teo; 0 si reflejado
//   eq_crossings: numero total de cruces por el plano ecuatorial theta = pi/2
//   final_cos_th: cos(theta_final) al escapar (cambia de signo en el borde exacto de cada subanillo n!)
//   max_h_err: error maximo |H| a lo largo de la geodesica
inline void trace_bardeen_ray_kerr(double a, double th_obs, double alpha, double beta,
                                   int& out_captured, int& out_crossings, double& out_final_cos, double& out_herr) {
    double r_start = 1000.0;
    double st0 = std::max(1e-7, std::sin(th_obs));
    double ct0 = std::cos(th_obs);
    // Parametros conservados exactos de Bardeen (1973) para observador asintotico:
    // Lz = -alpha * sin(th_obs), Q = beta^2 + (alpha^2 - a^2) * cos^2(th_obs)
    double Lz = -alpha * st0;
    double pth0_sq = beta * beta; // En th = th_obs: Theta(th_obs) = Q - cos^2(th_obs)*(Lz^2/sin^2 - a^2) = beta^2!
    double pth0 = (beta >= 0.0 ? -1.0 : 1.0) * std::sqrt(std::max(0.0, pth0_sq));
    // Nota de signo: beta > 0 (norte pantalla) => el rayo sube hacia polo norte (dtheta < 0 => pth0 < 0).
    double r_plus = 1.0 + std::sqrt(std::max(0.0, 1.0 - a * a));
    double D0 = r_start * r_start - 2.0 * r_start + a * a;
    double f0 = (r_start * r_start + a * a) - a * Lz;
    double gth0 = Lz - a * st0 * st0;
    double pr2 = ((f0 * f0) / D0 - pth0 * pth0 - (gth0 * gth0) / (st0 * st0)) / D0;
    if (pr2 <= 0.0) {
        out_captured = 0; out_crossings = 0; out_final_cos = ct0; out_herr = 0.0;
        return;
    }
    KerrState y{r_start, th_obs, 0.0, -std::sqrt(pr2), pth0};
    int crossings = 0;
    double max_h = 0.0;
    for (int step = 0; step < 32000; ++step) {
        if (y.r <= r_plus + 0.008) {
            out_captured = 1; out_crossings = crossings; out_final_cos = std::cos(y.th); out_herr = max_h;
            return;
        }
        if (y.r > r_start * 1.02 && y.pr > 0.0) {
            out_captured = 0; out_crossings = crossings; out_final_cos = std::cos(y.th); out_herr = max_h;
            return;
        }
        double h = clampd(0.014 * (y.r - r_plus) / (y.r * y.r + 1.0), 0.00008, 0.018);
        double st_cur = std::abs(std::sin(y.th));
        if (st_cur < 0.14) h = std::min(h, std::max(0.000015, 0.006 * st_cur));

        KerrState prev = y;
        kerr_step_rk4(y, a, Lz, h);
        if (y.th <= 0.0) { y.th = -y.th + 1e-9; y.pth = std::abs(y.pth); y.ph += PI; }
        if (y.th >= PI)  { y.th = 2.0 * PI - y.th - 1e-9; y.pth = -std::abs(y.pth); y.ph += PI; }

        if ((prev.th - 0.5 * PI) * (y.th - 0.5 * PI) <= 0.0) {
            crossings++;
        }
        if ((step & 31) == 0 && y.r < 30.0) {
            max_h = std::max(max_h, std::abs(kerr_hamiltonian(y, a, Lz)));
        }
    }
    out_captured = 1; out_crossings = crossings; out_final_cos = std::cos(y.th); out_herr = max_h;
}

inline void trace_bardeen_ray_teo(double r0, double J_spin, double dPhi, double th_obs, double alpha, double beta,
                                  int& out_transmitted, int& out_crossings_R, int& out_crossings_L,
                                  double& out_final_cos, double& out_herr) {
    double ell_start = 1000.0;
    double R0 = std::sqrt(ell_start * ell_start + r0 * r0);
    double st0 = std::max(1e-7, std::sin(th_obs));
    double N0, d1, om0, d2;
    worm_potentials(ell_start, r0, J_spin, dPhi, N0, d1, om0, d2);
    // En ell_start -> inf, N0 = exp(dPhi), om0 -> 0: parametro de impacto fisico b_phys = sqrt(alpha^2 + beta^2)
    // Con E_local = E / N0 = 1/N0 => Lz = -alpha * st0 / N0, pth0 = -beta / N0
    double Lz = (-alpha * st0) / N0;
    double pth0 = (-beta) / N0;
    double Eeff = 1.0 - om0 * Lz;
    double pell2 = (Eeff * Eeff) / (N0 * N0) - (pth0 * pth0 + (Lz * Lz) / (st0 * st0)) / (R0 * R0);
    if (pell2 <= 0.0) {
        out_transmitted = 0; out_crossings_R = 0; out_crossings_L = 0;
        out_final_cos = std::cos(th_obs); out_herr = 0.0;
        return;
    }
    WormState y{ell_start, th_obs, 0.0, -std::sqrt(pell2), pth0};
    int cr_R = 0, cr_L = 0;
    double max_h = 0.0;
    for (int step = 0; step < 36000; ++step) {
        if (std::abs(y.ell) > ell_start * 1.02 && (y.ell * y.pell > 0.0)) {
            out_transmitted = (y.ell < 0.0) ? 1 : 0;
            out_crossings_R = cr_R;
            out_crossings_L = cr_L;
            out_final_cos = std::cos(y.th);
            out_herr = max_h;
            return;
        }
        double R = std::sqrt(y.ell * y.ell + r0 * r0);
        double h = clampd(0.014 * R, 0.005, 0.35);
        double st_cur = std::abs(std::sin(y.th));
        if (st_cur < 0.14) h = std::min(h, std::max(0.0002, 0.025 * R * st_cur));

        WormState prev = y;
        worm_step_rk4(y, r0, J_spin, dPhi, Lz, h);
        if (y.th <= 0.0) { y.th = -y.th + 1e-9; y.pth = std::abs(y.pth); y.ph += PI; }
        if (y.th >= PI)  { y.th = 2.0 * PI - y.th - 1e-9; y.pth = -std::abs(y.pth); y.ph += PI; }

        if ((prev.th - 0.5 * PI) * (y.th - 0.5 * PI) <= 0.0) {
            double frac = std::abs(prev.th - 0.5 * PI) / (std::abs(prev.th - 0.5 * PI) + std::abs(y.th - 0.5 * PI) + 1e-18);
            double ell_hit = prev.ell + frac * (y.ell - prev.ell);
            if (ell_hit >= 0.0) cr_R++; else cr_L++;
        }
        if ((step & 31) == 0 && std::abs(y.ell) < 25.0) {
            max_h = std::max(max_h, std::abs(worm_hamiltonian(y, r0, J_spin, dPhi, Lz)));
        }
    }
    out_transmitted = (y.ell < 0.0) ? 1 : 0;
    out_crossings_R = cr_R;
    out_crossings_L = cr_L;
    out_final_cos = std::cos(y.th);
    out_herr = max_h;
}

} // namespace rt3dv2

EXPORT int render_frame_v2(const rt3dv2::RenderParamsV2* params, uint8_t* out_rgb, int n_threads) {
    if (!params || !out_rgb || params->width <= 0 || params->height <= 0) return -1;
    rt3dv2::FramePrecomp F = rt3dv2::build_frame_precomp(*params);
    int nt = std::max(1, std::min(n_threads, 8));
    std::atomic<int> next_row{0};
    constexpr int TILE_ROWS = 4;
    std::vector<std::thread> pool;
    auto worker = [&]() {
        while (true) {
            int y0 = next_row.fetch_add(TILE_ROWS, std::memory_order_relaxed);
            if (y0 >= params->height) break;
            int y1 = std::min(params->height, y0 + TILE_ROWS);
            for (int py = y0; py < y1; ++py) {
                for (int px = 0; px < params->width; ++px) {
                    rt3dv2::trace_pixel_v2(px, py, *params, F, out_rgb);
                }
            }
        }
    };
    for (int t = 0; t < nt; ++t) pool.emplace_back(worker);
    for (auto& th : pool) th.join();
    return 0;
}

EXPORT int trace_single_kerr_3d(double a, double th_obs, double alpha, double beta,
                                int* out_ints, double* out_dbls) {
    if (!out_ints || !out_dbls) return -1;
    int cap = 0, cr = 0;
    double fcos = 0.0, herr = 0.0;
    rt3dv2::trace_bardeen_ray_kerr(a, th_obs, alpha, beta, cap, cr, fcos, herr);
    out_ints[0] = cap;
    out_ints[1] = cr;
    out_dbls[0] = fcos;
    out_dbls[1] = herr;
    return 0;
}

EXPORT int trace_single_teo_3d(double r0, double J_spin, double dPhi, double th_obs, double alpha, double beta,
                               int* out_ints, double* out_dbls) {
    if (!out_ints || !out_dbls) return -1;
    int tr = 0, crR = 0, crL = 0;
    double fcos = 0.0, herr = 0.0;
    rt3dv2::trace_bardeen_ray_teo(r0, J_spin, dPhi, th_obs, alpha, beta, tr, crR, crL, fcos, herr);
    out_ints[0] = tr;
    out_ints[1] = crR;
    out_ints[2] = crL;
    out_dbls[0] = fcos;
    out_dbls[1] = herr;
    return 0;
}

// Verifica que en plena garganta rotante (ell_cam = 0.0, J != 0) la tetrada ZAMO tiene |H(t=0)| < 1e-14
// y conserva |H(t)| < 1e-9 al cruzar entre universos.
EXPORT int verify_zamo_throat_3d(double* out_metrics) {
    if (!out_metrics) return -1;
    using namespace rt3dv2;
    double r0 = 3.0 * std::sqrt(3.0), J = 0.94 * r0 * 0.35, dPhi = 0.08;
    double ell0 = 0.0, th0 = 1.22;
    double R0 = r0, st0 = std::sin(th0);
    double N_cam, d1, om_c, d2;
    worm_potentials(ell0, r0, J, dPhi, N_cam, d1, om_c, d2);
    double n_r = -0.82, n_th = 0.33, n_ph = std::sqrt(1.0 - 0.82 * 0.82 - 0.33 * 0.33);
    double zamo_denom = N_cam + om_c * R0 * st0 * n_ph;
    double E_zamo = 1.0 / zamo_denom;
    WormState ws{ell0, th0, 0.0, E_zamo * n_r, E_zamo * R0 * n_th};
    double Lz = E_zamo * R0 * st0 * n_ph;
    double h0_err = std::abs(worm_hamiltonian(ws, r0, J, dPhi, Lz));
    double max_herr = h0_err;
    for (int i = 0; i < 2000; ++i) {
        worm_step_rk4(ws, r0, J, dPhi, Lz, 0.015);
        max_herr = std::max(max_herr, std::abs(worm_hamiltonian(ws, r0, J, dPhi, Lz)));
    }
    out_metrics[0] = h0_err;
    out_metrics[1] = max_herr;
    out_metrics[2] = ws.ell;
    return 0;
}
