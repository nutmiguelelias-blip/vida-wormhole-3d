# Predicción Sellada — Agujero Negro, Agujero Blanco y Agujero de Gusano (Lean 4 + GR + Cuántica + Physika)

Fecha: 2026-12-19
Carpeta: `D:\antigravity-trabajo\agujero-negro-wormhole-lean-20261219\`
Protocolo: `pacto` + `vida-laboratorio` (este archivo y su `.sha256` se fijan **antes** de ejecutar cualquier simulación nueva).

## Alcance y fuentes heredadas (de los hilos fijados / previos)
- `D:\VIDA-M87-Universe-2-20261217`: `Universe2.lean` (31 teoremas condicionales), `Bases.lean`/`Enlace.lean`/`Grid.lean` (35 declaraciones Lean 4.36), `CONTROL-ESPECTRAL.md` (degeneración racional exacta `532/g1 = 590/g2 = 550`), `Analisis-U2.md`.
- `D:\vf-m87-cine-20261216`: `physika 0.2.0` (Jolt 5.7.0), `rotores.py` (73 marcadores), `rayos.cpp`, `disco.cpp`, `dimensiones.py`, `cuantica.py`.
- `D:\antigravity-trabajo\nvidia-1650-vida-steroids-20261217`: `RELEVO-V041-Y-AVALANCHA.md` (complementos de Schur por bloques, sin mezclar metáforas con física teórica) y `lean/antivida_hadamard_duality.lean`.
- `D:\antigravity-trabajo\peso-de-la-informacion\RESULTADO.md`: cota de Landauer `k_B T ln 2` y disciplina de predicción sellada previa.

## Predicciones falsables (selladas antes de simular)

### Grupo L — Validación formal en Lean 4
- **L1 (Pureza formal):** `lean/WormholeBlackHole.lean` compila con código `0` en Lean `4.36.0`, tiene `0` tokens prohibidos (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `extern`), y el `100 %` de los `#print axioms` pertenecen a `{propext, Classical.choice, Quot.sound}`.
- **L2 (Cobertura de las 4 familias):** contiene pruebas formales sin huecos de: (a) estructura causal Kruskal-Szekeres (`III → I` prohibida, `IV → I`/`IV → III` permitidas, `II` trampa futura, `T → -T` intercambia `II ↔ IV` dejando `I` y `III` fijas, preservación del invariante `U·V = T² - X²`); (b) garganta estática Morris-Thorne / Ellis-Bronnikov (*flare-out* `b'(r0) < 1 ⇒ ρ + p_r < 0`, violación NEC en la garganta, barrera nula `r² ≥ r0²`); (c) mecánica cuántica bilateral (pureza global `1` vs pureza reducida estrictamente `< 1`, teorema de **no-señalización** para unitarias y canales CPTP de Kraus locales en `L`, simetría de evolución temporal opuesta `H_R - H_L`, e identidad de determinante de complemento de Schur); (d) degeneración espectral bilateral (`λ1/g1 = λ2/g2` para `g1 ≠ g2`, e inyectividad para un mismo `g > 0`).

### Grupo G — Simulación relativista (`sim/gr_wormhole.py`)
- **G1 (No-travesabilidad de Kruskal `III → I`):** de `200` curvas causales futuras (nulas y temporales) lanzadas desde la Región III (`U > 0, V < 0`), exactamente **`0 / 200`** entran en la Región I (`U < 0, V > 0`).
- **G2 (Agujero blanco `IV` y trampa `II`):** desde la Región IV (`U < 0, V < 0`), al menos `1` rayo nulo sale a la Región I y al menos `1` sale a la Región III; de las curvas iniciadas en la Región II (`U > 0, V > 0`), el `100 %` permanece en II hasta `T² - X² = 1` sin regresar a I ni a III.
- **G3 (Agujero de gusano atravesable Ellis-Bronnikov, `r0 = 1`):** con geodésicas nulas integradas desde `ℓ = -20`: `100 %` de los rayos con `b ∈ [0, 0.999]` cruzan suavemente a `ℓ > 0`, y `100 %` con `b ∈ [1.001, 4.0]` se reflejan de vuelta a `ℓ < 0`. Error máximo de la integral primera `|E² - (dℓ/dλ)² - L²/(ℓ²+r0²)| < 10⁻¹⁰` y discrepancia entre DOP853 y cuadratura independiente `< 10⁻⁵` rad (para `b ≥ 1.01`).
- **G4 (Degeneración de sombra vs flujo interior y espectro):** escalando Ellis-Bronnikov a `r0 = 3√3 M` (mismo radio crítico de sombra aparente que Schwarzschild), el contorno exterior coincide (`Δb_crit < 10⁻¹²`), pero el interior (`b < b_crit`) transmite `100 %` de los rayos de `ℓ < 0` en Ellis-Bronnikov frente a `0 %` de rayos de Región III en Schwarzschild. Con un potencial de corrimiento asimétrico `Φ(ℓ)`, una emisión de `532 nm` y una de `590 nm` con factores distintos `g1 = 266/275` y `g2 = 59/55` colisionan exactamente en `550 nm` (residuo `< 10⁻¹² nm`).
- **G5 (Tiempo coordenado vs propio):** en Schwarzschild exterior (`r = 10M → 2.001M`), `Δt` diverge como `-2M ln(r/2M - 1)` y supera `3 × Δτ`; en Ellis-Bronnikov (`ℓ = -10 → +10, b = 0, Φ = 0`), `Δt = Δτ = 20` con error `< 10⁻¹⁰`.

### Grupo Q — Simulación cuántica bilateral (`sim/quantum_er_epr.py`)
- **Q1 (TFD 2 qubits, `βΔ ∈ [0, 4]`, 21 puntos):** error de pureza global `< 10⁻¹⁴`, error de pureza reducida frente a `(1 + e^{-2βΔ})/(1 + e^{-βΔ})²` `< 10⁻¹⁴`, y `S(ρ_R) > 0` en todos los puntos (`S(0) = ln 2`).
- **Q2 (No-Señalización exacta):** sobre `500` unitarias locales aleatorias `U_L ∈ SU(2)` y `50` canales CPTP de Kraus en el lado L para `βΔ ∈ {0, 1, 2}`, `max ||ρ_R' - ρ_R||_F < 10⁻¹⁴`.
- **Q3 (Tiempo opuesto y entrelazamiento):** `||(H_R - H_L)|TFD⟩|| < 10⁻¹⁴`, `||(H_R + H_L)|TFD⟩|| > 0.1` (para `Δ = 1`), `<Z_L Z_R> = 1`, y `<X_L X_R> = sech(βΔ/2)` con error `< 10⁻¹⁴`.
- **Q4 (Protocolo de acoplamiento no-local tipo Gao-Jafferis-Wall, `exp(i g Z_L Z_R)`):** con `g = 0`, aplicar `R_x(π/2)_L` produce cambio `|Δ⟨Y_R⟩| < 10⁻¹⁴`; con `g = π/4` (interacción bilateral externa explícita), la misma rotación en `L` produce `|Δ⟨Y_R⟩| > 0.5` en `βΔ ∈ {0, 1}`.
- **Q5 (Schur / información mutua gaussiana):** para `ρ ∈ [0, 0.99]`, `I(L;R) = 0.5 ln(det A · det C / det M)` coincide con `-0.5 ln(1 - ρ²)` con error `< 10⁻¹⁴` y vale `0` únicamente en `ρ = 0`.

### Grupo P — Análogo mecánico en `physika 0.2.0` (Jolt 5.7.0, `sim/physika_throat_bench.py`)
*Etiqueta explícita: banco newtoniano de cuerpos rígidos; NO resuelve Relatividad General ni cuántica.*
- **P1 (Barrera cerrada `z = 0`):** `25` esferas (`r = 0.20 m`) lanzadas desde `z = -3.0 m` con `v_z ∈ [1, 10] m/s` contra una pared estática en `z = 0`: `0 / 25` cruzan a `z > 0` (si hubiera *tunneling* a `substeps=1`, se reporta como fallo y se re-evalúa a `substeps=16`).
- **P2 (Garganta abierta `r0 = 1.50 m`):** anillo poligonal de `24` bloques en `z = 0` dejando abertura de radio interior `1.50 m`; `21` esferas (`r = 0.20 m`) con `b ∈ [0.0, 2.5] m` a `v_z = 4.0 m/s`: `100 %` con `b ≤ 1.20 m` cruzan `z > +1.0 m`, y `100 %` con `b ≥ 1.40 m` (y `b ≤ 2.20 m` chocando el anillo) NO cruzan `z > +1.0 m` (se desvían o rebotan).
- **P3 (Atlas bilateral contrarrotativo `H_R - H_L`, `73` pares, `241` cuadros):** `max |φ_R(t) + φ_L(t)| < 10⁻⁴ rad` y error máximo respecto a `±Ω(r)·t` `< 10⁻⁴ rad` tanto en `substeps=1` como en `substeps=16`.

## Criterio de honestidad
Toda predicción que falle se conservará sin reinterpretar ni reajustar umbrales tras ver los datos.
