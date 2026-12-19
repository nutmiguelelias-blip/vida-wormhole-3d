// Trazador de Rayos 3D Relativista: Agujero Negro de Kerr/Schwarzschild vs.
// Agujero de Gusano Atravesable Rotante de Teo / Ellis-Bronnikov (Dos Universos).
// Integración Hamiltoniana RK4 en 3D completo + CIE 1931 (532 nm / 590 nm) + Subanillos n=0,1,2.
// Compilación: clang++ -O3 -std=c++17 -shared -o raytracer3d_wormhole.dll raytracer3d_wormhole.cpp

#include <cmath>
#include <cstdint>
#include <algorithm>
#include <thread>
#include <vector>

#if defined(_WIN32)
#define EXPORT extern "C" __declspec(dllexport)
#else
#define EXPORT extern "C"
#endif

namespace rt3d {

constexpr double PI = 3.14159265358979323846;
constexpr double TWO_PI = 2.0 * PI;

inline double clampd(double x, double lo, double hi) {
    return x < lo ? lo : (x > hi ? hi : x);
}

inline double smoothstep(double e0, double e1, double x) {
    double t = clampd((x - e0) / (e1 - e0), 0.0, 1.0);
    return t * t * (3.0 - 2.0 * t);
}

// Aproximación analítica gaussiana multi-lóbulo de CIE 1931 2-deg (Wyman, Sloan & Shirley 2013)
// para transformar cualquier longitud de onda observada lambda_nm [380..780] a sRGB lineal exacto.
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
    // Matriz CIE XYZ -> Linear sRGB (D65)
    R = std::max(0.0,  3.2406 * X - 1.5372 * Y - 0.4986 * Z);
    G = std::max(0.0, -0.9689 * X + 1.8758 * Y + 0.0415 * Z);
    B = std::max(0.0,  0.0557 * X - 0.2040 * Y + 1.0570 * Z);
}

// Ruido determinista 2D suave para estructura espiral turbulenta del disco 3D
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
    double radial = smoothstep(r_in, r_in + 0.65, r) * std::exp(-0.21 * (r - r_in)) * smoothstep(r_out, r_out - 5.5, r);
    // En el otro lado modulamos con asimetría coronal inferior (inspirada en el perfil de U2)
    double asym = other_side ? (0.55 + 0.75 * (0.5 - 0.5 * std::sin(phi))) : 1.0;
    return radial * (0.28 + 0.75 * spiral + 0.45 * n2) * asym;
}

inline void sky_background(double theta, double phi, bool other_side, double& sr, double& sg, double& sb) {
    // Fondo estelar sutil y nebulosa diferenciada entre Nuestro Universo y el Otro Lado
    double u = (phi / TWO_PI - std::floor(phi / TWO_PI)) * 180.0;
    double v = (theta / PI) * 90.0;
    double st = vnoise(u * 2.2, v * 2.2, 396, other_side ? 9001u : 7001u);
    double star = std::pow(clampd((st - 0.84) / 0.16, 0.0, 1.0), 6.0) * 1.4;
    double band = std::exp(-14.0 * std::pow(theta - 0.5 * PI, 2.0));
    if (!other_side) {
        sr = 0.008 + 0.022 * band + star * 1.0;
        sg = 0.010 + 0.018 * band + star * 0.96;
        sb = 0.018 + 0.032 * band + star * 0.90;
    } else {
        // Otro lado: nebulosa esmeralda-azulada distintiva dentro de la garganta
        double swirl = 0.5 + 0.5 * std::sin(3.0 * phi + 4.0 * std::cos(2.0 * theta));
        sr = 0.006 + 0.020 * band * swirl + star * 0.75;
        sg = 0.028 + 0.095 * band * (0.4 + 0.6 * swirl) + star * 1.05;
        sb = 0.032 + 0.085 * band + star * 0.95;
    }
}

// ----------------------------------------------------------------------------
// 1. INTEGRACIÓN 3D KERR / SCHWARZSCHILD EN TIEMPO DE MINO
// ----------------------------------------------------------------------------
struct KerrState {
    double r, th, ph, pr, pth;
};

inline double kerr_hamiltonian(const KerrState& s, double a, double Lz) {
    double r2 = s.r * s.r, a2 = a * a;
    double D = r2 - 2.0 * s.r + a2;
    double st = std::max(1e-7, std::sin(s.th));
    double s2 = st * st;
    double f = (r2 + a2) - a * Lz;
    double gth = Lz - a * s2;
    return 0.5 * (D * s.pr * s.pr + s.pth * s.pth - (f * f) / D + (gth * gth) / s2);
}

inline KerrState kerr_rhs(const KerrState& s, double a, double Lz) {
    double r2 = s.r * s.r, a2 = a * a;
    double D = r2 - 2.0 * s.r + a2;
    double st = std::max(1e-7, std::sin(s.th));
    double ct = std::cos(s.th);
    double s2 = st * st;
    double f = (r2 + a2) - a * Lz;
    double gth = Lz - a * s2;

    KerrState d;
    // Invertimos dirección temporal (trazado hacia atrás desde cámara hacia fuente: E=+1 hacia atrás)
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

// ----------------------------------------------------------------------------
// 2. INTEGRACIÓN 3D AGUJERO DE GUSANO ATRAVESABLE ROTANTE (TEO / ELLIS)
// ----------------------------------------------------------------------------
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
    double st = std::max(1e-7, std::sin(s.th));
    double N, dN, om, dom;
    worm_potentials(s.ell, r0, J_spin, dPhi, N, dN, om, dom);
    double E_eff = 1.0 - om * Lz;
    return 0.5 * (-(E_eff * E_eff) / (N * N) + s.pell * s.pell + (s.pth * s.pth + (Lz * Lz) / (st * st)) / R2);
}

inline WormState worm_rhs(const WormState& s, double r0, double J_spin, double dPhi, double Lz) {
    double R2 = s.ell * s.ell + r0 * r0;
    double st = std::max(1e-7, std::sin(s.th));
    double ct = std::cos(s.th);
    double s2 = st * st;
    double N, dN, om, dom;
    worm_potentials(s.ell, r0, J_spin, dPhi, N, dN, om, dom);
    double E_eff = 1.0 - om * Lz;
    // Derivada de U_t(ell) = - (1 - om*Lz)^2 / (2 N^2):
    // dU_t/dell = [ (1 - om*Lz) * dom * Lz * N + (1 - om*Lz)^2 * dN ] / N^3
    // dp_ell/dlam = -dH/dell = ell*(pth^2 + Lz^2/s2)/R2^2 - dU_t/dell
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

struct RenderParams {
    int width;
    int height;
    int mode;        // 0 = Kerr BH, 1 = Traversable Wormhole (Teo/Ellis), 2 = Split 50/50
    int color_mode;  // 0 = Arcoiris CIE 1931 (590+532nm), 1 = Mapa de Origen/Subanillos
    double cam_r;    // Distancia camara (ej. 32.0 M)
    double cam_inc;  // Inclinacion [rad] (ej. 72 deg)
    double cam_az;   // Azimut [rad]
    double fov_y;    // FOV vertical [rad]
    double spin_a;   // Spin a/M en Kerr [0..0.99] o J en Teo
    double r0_throat;// Radio garganta (ej. 5.1961524 para igualar sombra)
    double q_other;  // Intensidad disco del otro lado (ej. 1.0)
    double dPhi;     // Salto potencial gravitatorio entre lados
    double time_s;   // Tiempo animacion
};

inline void accumulate_crossing(double r_hit, double phi_hit, double Lz, double spin_a,
                                double q_scale, bool other_side, double N_ratio, int color_mode,
                                int order_n, double time_s, double r_in,
                                double& acc_R, double& acc_G, double& acc_B) {
    double em = disk_emissivity(r_hit, phi_hit, time_s, r_in, 22.0, other_side);
    if (em <= 1e-6) return;
    // Factor de frecuencia g = nu_obs / nu_em (Kepleriano + gravitatorio)
    double om_k = (other_side ? -1.0 : 1.0) / (std::pow(r_hit, 1.5) + (other_side ? -spin_a : spin_a));
    double grav = other_side ? (N_ratio * std::sqrt(clampd(1.0 - 1.0 / r_hit, 0.25, 1.0)))
                             : std::sqrt(clampd(1.0 - 3.0 / r_hit, 0.08, 1.0));
    double denom = std::max(0.22, 1.0 - om_k * Lz);
    double g = clampd(grav / denom, 0.25, 2.4);
    double intensity = q_scale * em * g * g * g;

    if (color_mode == 0) {
        // Línea base: 590 nm (ámbar) en nuestro lado, 532 nm (verde) en el otro lado + continuo térmico suave
        double lam_em = other_side ? 532.0 : 590.0;
        double lam_obs = lam_em / g;
        double cR, cG, cB;
        wavelength_to_linear_rgb(lam_obs, cR, cG, cB);
        // Mezcla física línea estrecha + continuo templado desplazado para evitar recorte negro fuera de [380,780]
        double wR = other_side ? 0.18 : 1.05;
        double wG = other_side ? 0.95 : 0.62;
        double wB = other_side ? 0.65 : 0.22;
        acc_R += intensity * (0.72 * cR + 0.35 * wR * g);
        acc_G += intensity * (0.72 * cG + 0.35 * wG * std::pow(g, 0.8));
        acc_B += intensity * (0.72 * cB + 0.35 * wB * std::pow(g, 1.3));
    } else {
        // Mapa científico: dorado = nuestro lado n=0, blanco-cian = subanillos n>=1, verde = otro lado (ℓ < 0)
        if (other_side) {
            acc_R += intensity * 0.10;
            acc_G += intensity * 1.15;
            acc_B += intensity * 0.55;
        } else if (order_n == 0) {
            acc_R += intensity * 1.10;
            acc_G += intensity * 0.58;
            acc_B += intensity * 0.12;
        } else {
            acc_R += intensity * 0.85;
            acc_G += intensity * 0.95;
            acc_B += intensity * 1.25;
        }
    }
}

inline void trace_pixel(int px, int py, const RenderParams& P, uint8_t* out_rgb) {
    double aspect = double(P.width) / double(P.height);
    double tan_half = std::tan(0.5 * P.fov_y);
    double sx = ((2.0 * (px + 0.5) / double(P.width)) - 1.0) * aspect * tan_half;
    double sy = (1.0 - (2.0 * (py + 0.5) / double(P.height))) * tan_half;

    // Dirección local unitaria del rayo saliendo de la cámara hacia la escena:
    // Base ortonormal en (r_cam, th_cam, ph_cam):
    // e_fwd = -e_r, e_right = -e_phi (para que x pantalla positivo sea -phi / derecha vista desde fuera), e_up = -e_theta
    double inv_n = 1.0 / std::sqrt(1.0 + sx * sx + sy * sy);
    double n_r  = -1.0 * inv_n;
    double n_th = -sy * inv_n;
    double n_ph = -sx * inv_n;

    int eff_mode = P.mode;
    if (P.mode == 2) {
        eff_mode = (px < P.width / 2) ? 0 : 1;
    }

    double acc_R = 0.0, acc_G = 0.0, acc_B = 0.0;
    double st0 = std::max(1e-6, std::sin(P.cam_inc));

    if (eff_mode == 0) {
        // KERR / SCHWARZSCHILD
        double a = clampd(P.spin_a, 0.0, 0.99);
        double r0 = P.cam_r;
        double r_plus = 1.0 + std::sqrt(std::max(0.0, 1.0 - a * a));
        double r_isco = 6.0; // aproximación borde interior disco estético/físico comparable (o r_in suave)
        if (a > 0.01) {
            double Z1 = 1.0 + std::cbrt(1.0 - a * a) * (std::cbrt(1.0 + a) + std::cbrt(1.0 - a));
            double Z2 = std::sqrt(3.0 * a * a + Z1 * Z1);
            r_isco = 3.0 + Z2 - std::sqrt((3.0 - Z1) * (3.0 + Z1 + 2.0 * Z2));
        }
        double D0 = r0 * r0 - 2.0 * r0 + a * a;
        double Sig0 = r0 * r0 + a * a * std::cos(P.cam_inc) * std::cos(P.cam_inc);
        // En observador lejano ZAMO / asintótico con E = 1:
        // Lz ≈ r0 * sin(th0) * n_ph * sqrt(D0 / r0^2), p_th ≈ r0 * n_th, p_r fijado exactamente por H = 0
        double metric_t = std::sqrt(D0 / Sig0);
        double Lz = (r0 * st0 * n_ph) / metric_t;
        double pth = (std::sqrt(Sig0) * n_th) / metric_t;
        double f0 = (r0 * r0 + a * a) - a * Lz;
        double gth0 = Lz - a * st0 * st0;
        double pr2 = ((f0 * f0) / D0 - pth * pth - (gth0 * gth0) / (st0 * st0)) / D0;
        double pr = (n_r < 0 ? -1.0 : 1.0) * std::sqrt(std::max(0.0, pr2));

        KerrState y{r0, P.cam_inc, P.cam_az, pr, pth};
        int crossings = 0;
        bool captured = false;
        for (int step = 0; step < 2200; ++step) {
            if (y.r <= r_plus * 1.015) { captured = true; break; }
            if (y.r > P.cam_r * 1.35 && y.pr > 0.0) break;
            double D = y.r * y.r - 2.0 * y.r + a * a;
            // Paso adaptativo en tiempo de Mino
            double h = clampd(0.035 * (y.r - r_plus) / (y.r * y.r + 1.0), 0.00015, 0.035);
            if (std::abs(y.th - 0.5 * PI) < 0.08) h = std::min(h, 0.008);
            double st_cur = std::abs(std::sin(y.th));
            if (st_cur < 0.12) h = std::min(h, std::max(0.00005, 0.012 * st_cur));
            (void)D;
            KerrState prev = y;
            kerr_step_rk4(y, a, Lz, h);
            if (y.th <= 0.0) { y.th = -y.th + 1e-7; y.pth = std::abs(y.pth); y.ph += PI; }
            if (y.th >= PI)  { y.th = 2.0 * PI - y.th - 1e-7; y.pth = -std::abs(y.pth); y.ph += PI; }

            double c0 = prev.th - 0.5 * PI;
            double c1 = y.th - 0.5 * PI;
            if (c0 * c1 <= 0.0 && crossings < 4) {
                double frac = std::abs(c0) / (std::abs(c0) + std::abs(c1) + 1e-15);
                double r_hit = prev.r + frac * (y.r - prev.r);
                double ph_hit = prev.ph + frac * (y.ph - prev.ph);
                accumulate_crossing(r_hit, ph_hit, Lz, a, 1.0, false, 1.0, P.color_mode,
                                    crossings, P.time_s, std::max(3.2, r_isco), acc_R, acc_G, acc_B);
                crossings++;
            }
        }
        if (!captured) {
            double sr, sg, sb;
            sky_background(y.th, y.ph, false, sr, sg, sb);
            acc_R += sr; acc_G += sg; acc_B += sb;
        }
    } else {
        // AGUJERO DE GUSANO ATRAVESABLE (TEO / ELLIS-BRONNIKOV, DOS LADOS ℓ > 0 y ℓ < 0)
        double r0 = P.r0_throat;
        double J = P.spin_a * r0 * 0.35; // giro suave de marco en la garganta
        double ell0 = std::sqrt(std::max(1.0, P.cam_r * P.cam_r - r0 * r0));
        double R0 = std::sqrt(ell0 * ell0 + r0 * r0);
        double N_cam, dN_c, om_c, dom_c;
        worm_potentials(ell0, r0, J, P.dPhi, N_cam, dN_c, om_c, dom_c);

        // E = 1 en cámara: (E - om*Lz)/N_cam = |p_local|
        double Lz = (R0 * st0 * n_ph) / N_cam;
        double pth = (R0 * n_th) / N_cam;
        double E_eff = 1.0 - om_c * Lz;
        double pell2 = (E_eff * E_eff) / (N_cam * N_cam) - (pth * pth + (Lz * Lz) / (st0 * st0)) / (R0 * R0);
        double pell = (n_r < 0 ? -1.0 : 1.0) * std::sqrt(std::max(0.0, pell2));

        WormState y{ell0, P.cam_inc, P.cam_az, pell, pth};
        int crossings_R = 0, crossings_L = 0;
        double r_in_wh = std::max(6.0, r0 * 1.12);
        for (int step = 0; step < 2400; ++step) {
            if (std::abs(y.ell) > ell0 * 1.35 && (y.ell * y.pell > 0.0)) break;
            double R = std::sqrt(y.ell * y.ell + r0 * r0);
            double h = clampd(0.05 * R, 0.02, 0.45);
            if (std::abs(y.th - 0.5 * PI) < 0.08) h = std::min(h, 0.05);
            double st_cur = std::abs(std::sin(y.th));
            if (st_cur < 0.12) h = std::min(h, std::max(0.001, 0.12 * R * st_cur));

            WormState prev = y;
            worm_step_rk4(y, r0, J, P.dPhi, Lz, h);
            if (y.th <= 0.0) { y.th = -y.th + 1e-7; y.pth = std::abs(y.pth); y.ph += PI; }
            if (y.th >= PI)  { y.th = 2.0 * PI - y.th - 1e-7; y.pth = -std::abs(y.pth); y.ph += PI; }

            double c0 = prev.th - 0.5 * PI;
            double c1 = y.th - 0.5 * PI;
            if (c0 * c1 <= 0.0 && (crossings_R + crossings_L) < 6) {
                double frac = std::abs(c0) / (std::abs(c0) + std::abs(c1) + 1e-15);
                double ell_hit = prev.ell + frac * (y.ell - prev.ell);
                double ph_hit = prev.ph + frac * (y.ph - prev.ph);
                double R_hit = std::sqrt(ell_hit * ell_hit + r0 * r0);
                bool other = (ell_hit < 0.0);
                if (!other && crossings_R < 4) {
                    accumulate_crossing(R_hit, ph_hit, Lz, P.spin_a, 1.0, false, 1.0, P.color_mode,
                                        crossings_R, P.time_s, r_in_wh, acc_R, acc_G, acc_B);
                    crossings_R++;
                } else if (other && P.q_other > 0.0 && crossings_L < 4) {
                    double N_em, d1, d2, d3;
                    worm_potentials(ell_hit, r0, J, P.dPhi, N_em, d1, d2, d3);
                    accumulate_crossing(R_hit, ph_hit, Lz, P.spin_a, P.q_other, true, N_em / N_cam, P.color_mode,
                                        crossings_L, P.time_s, r_in_wh, acc_R, acc_G, acc_B);
                    crossings_L++;
                }
            }
        }
        bool ended_other = (y.ell < 0.0);
        double sr, sg, sb;
        sky_background(y.th, y.ph, ended_other, sr, sg, sb);
        double q_sky = ended_other ? std::max(0.15, P.q_other) : 1.0;
        acc_R += q_sky * sr; acc_G += q_sky * sg; acc_B += q_sky * sb;
    }

    // Línea divisoria sutil en modo Split 50/50
    if (P.mode == 2 && std::abs(px - P.width / 2) <= 1) {
        acc_R = 0.85; acc_G = 0.85; acc_B = 0.90;
    }

    // Compresión ACES / Reinhard suave + gamma sRGB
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

} // namespace rt3d

EXPORT int render_frame(const rt3d::RenderParams* params, uint8_t* out_rgb, int n_threads) {
    if (!params || !out_rgb || params->width <= 0 || params->height <= 0) return -1;
    int nt = std::max(1, std::min(n_threads, 4));
    std::vector<std::thread> pool;
    auto worker = [&](int tid) {
        for (int py = tid; py < params->height; py += nt) {
            for (int px = 0; px < params->width; ++px) {
                rt3d::trace_pixel(px, py, *params, out_rgb);
            }
        }
    };
    for (int t = 0; t < nt; ++t) pool.emplace_back(worker, t);
    for (auto& th : pool) th.join();
    return 0;
}

// Prueba física directa para auditoría PR3D:
// 1. Verifica conservación del Hamiltoniano 3D fuera del plano ecuatorial en Kerr (a=0.8) y Teo (r0=5.196, J=1.2).
// 2. Mide por bisección de captura 3D el parámetro de impacto crítico b_crit en Schwarzschild (a=0) desde r_cam=1e5.
EXPORT int verify_physics_3d(double* out_metrics) {
    if (!out_metrics) return -1;
    using namespace rt3d;

    // 1. Conservación Hamiltoniana Kerr 3D (inclinado, fuera del ecuador)
    double a = 0.8, Lz = 2.4;
    KerrState ks{20.0, 1.05, 0.0, -0.85, 1.6};
    // Ajustar pr exacto para H = 0
    double D0 = ks.r * ks.r - 2.0 * ks.r + a * a;
    double st0 = std::sin(ks.th);
    double f0 = (ks.r * ks.r + a * a) - a * Lz;
    double gth0 = Lz - a * st0 * st0;
    ks.pr = -std::sqrt(((f0 * f0) / D0 - ks.pth * ks.pth - (gth0 * gth0) / (st0 * st0)) / D0);
    double max_h_kerr = 0.0;
    for (int i = 0; i < 8000; ++i) {
        kerr_step_rk4(ks, a, Lz, 0.0004);
        max_h_kerr = std::max(max_h_kerr, std::abs(kerr_hamiltonian(ks, a, Lz)));
        if (ks.r < 3.2) break;
    }

    // 2. Conservación Hamiltoniana Gusano 3D rotante con salto de potencial
    double r0 = 3.0 * std::sqrt(3.0), J = 1.1, dPhi = 0.15;
    WormState ws{18.0, 1.10, 0.0, 0.0, 1.5};
    double N0, d1, om0, d2;
    worm_potentials(ws.ell, r0, J, dPhi, N0, d1, om0, d2);
    double R2 = ws.ell * ws.ell + r0 * r0;
    double stw = std::sin(ws.th);
    double Eeff = 1.0 - om0 * Lz;
    ws.pell = -std::sqrt((Eeff * Eeff) / (N0 * N0) - (ws.pth * ws.pth + Lz * Lz / (stw * stw)) / R2);
    double max_h_worm = 0.0;
    for (int i = 0; i < 2000; ++i) {
        worm_step_rk4(ws, r0, J, dPhi, Lz, 0.02);
        max_h_worm = std::max(max_h_worm, std::abs(worm_hamiltonian(ws, r0, J, dPhi, Lz)));
    }

    // 3. Bisección de b_crit 3D en Schwarzschild (a = 0) con integrador Kerr 3D fuera del ecuador
    auto captured_at_b = [](double b) -> bool {
        double r_start = 400.0;
        double th_start = 1.15; // rayo inclinado 3D
        double st = std::sin(th_start);
        // Repartir momento angular total L = b en componentes Lz y p_theta 3D!
        double Lz_test = 0.6 * b * st;
        double pth_test = std::sqrt(std::max(0.0, b * b - (Lz_test * Lz_test) / (st * st)));
        double D = r_start * r_start - 2.0 * r_start;
        double f = r_start * r_start;
        double pr = -std::sqrt(std::max(0.0, ((f * f) / D - b * b) / D));
        KerrState y{r_start, th_start, 0.0, pr, pth_test};
        for (int k = 0; k < 6000; ++k) {
            if (y.r <= 2.03) return true;
            if (y.r > r_start * 1.05 && y.pr > 0.0) return false;
            double h = clampd(0.03 * (y.r - 2.0) / (y.r * y.r + 1.0), 0.0002, 0.04);
            kerr_step_rk4(y, 0.0, Lz_test, h);
        }
        return true;
    };
    double lo = 5.0, hi = 5.4;
    for (int it = 0; it < 36; ++it) {
        double mid = 0.5 * (lo + hi);
        if (captured_at_b(mid)) lo = mid; else hi = mid;
    }
    double b_crit_measured = 0.5 * (lo + hi);

    out_metrics[0] = max_h_kerr;
    out_metrics[1] = max_h_worm;
    out_metrics[2] = b_crit_measured;
    out_metrics[3] = std::abs(b_crit_measured - 3.0 * std::sqrt(3.0));
    out_metrics[4] = ws.ell; // confirma que ws cruzó a ell < 0!
    return 0;
}
