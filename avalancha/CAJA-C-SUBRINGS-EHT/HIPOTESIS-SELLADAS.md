# HIPÓTESIS SELLADAS — Caja C (subanillos n=1..4 y contraste EHT M87* 2017)

Fecha: 2026-12-19. Redactadas ANTES de escribir código, compilar o calcular nada.
Base teórica previa (sin cálculo): en las tres ramas el coeficiente de deflexión fuerte es
a = 1 (Schwarzschild: (du/dφ)² ≈ (u-u_c)² en b_c; Ellis-Bronnikov: (dl/dφ)² ≈ l² en l=0 para
b=r0), así que α(b) ≈ -ln(eps) + const y cada media vuelta extra (Δα = π) multiplica eps por e^{-π}.

Definiciones fijadas de antemano:
- Desviación α = φ_total − π; eps_n = |b_n − b_crit|/b_crit con α(b_n) = n·π, n = 1,2,3,4.
- Rama transmitida EB: φ_total = ∫_{-∞}^{+∞} dφ/dl dl para b < r0 (cruza la garganta).
- Ajuste EHT: se usan las 8 tablas combinadas; el ajuste principal EXCLUYE las líneas base
  intra-sitio (rho < 0.1 Gλ: ALMA-APEX, SMA-JCMT), que ven emisión extendida del chorro;
  el conjunto completo se reporta también como control.

## H1 (asintótica e^{-π}, tres ramas)
El cociente eps_4/eps_3 coincide con e^{-π} = 0.0432139 con error relativo < 0.5 % en las tres
ramas (Schwarzschild, EB reflejada, EB transmitida). El cociente eps_2/eps_1 coincide con error
relativo < 10 % en las tres ramas.

## H2 (convergencia monótona)
En cada rama, el error relativo |eps_{n+1}/eps_n / e^{-π} − 1| decrece estrictamente con n
(n = 1→2, 2→3, 3→4).

## H3 (Schwarzschild más ancho que EB reflejada)
Para cada n = 1..4, eps_n(Schwarzschild) > 2 · eps_n(EB reflejada)
(por la constante de deflexión fuerte: Schwarzschild ≈ ln[216(7−4√3)] − π ≈ −0.40,
EB ≈ 2 ln 2 − π ≈ −1.76, factor esperado ≈ e^{1.36} ≈ 3.9).

## H4 (diámetro del anillo EHT)
El ajuste del anillo gaussiano-J0 con interior oscuro (eta = 0) sobre las 8 tablas
(sin intra-sitio) da un diámetro 2·R0 dentro de [38, 46] µas.

## H5 (rechazo del relleno central)
Sin reoptimizar V0, el chi² ponderado en eta = 0.35 empeora al menos un +50 % respecto a eta = 0.
Reoptimizando V0, el empeoramiento en eta = 0.35 sigue siendo al menos +25 %.

## H6 (cota superior de luz del otro lado)
La fracción eta_max en la que el chi² ponderado (sin reoptimizar) empeora un +10 % es < 0.10.

## H7 (Lean)
SubringsEHT.lean compila con lean 4.36.0 (código 0) con >= 10 teoremas públicos, y
`#print axioms` solo muestra axiomas dentro de {propext, Classical.choice, Quot.sound}
(o ninguno).
