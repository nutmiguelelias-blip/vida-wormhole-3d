# RESULTADO — Caja A: Kerr ecuatorial, horizonte interno y garganta rotante de Teo

**Estado: FINAL** (2026-12-19). Modelo: claude-opus-5-5.

| Artefacto | SHA-256 |
|---|---|
| `HIPOTESIS-SELLADAS.md` (sellado antes de todo cálculo) | `e6172fa6b5f6149970a10866ea1548b0ff0f0b62ecfce93c2d7094dea00cec5f` |
| `KerrTeo.lean` | `b1bc0595deae1d305866d5a63237960883113f7b42d2131fc0594709dd9e33db` |
| `kerr_teo_sim.py` | `9f167f972e819dd1285292ec9741d09f7bb275e2f3adb54205777e34fc234c96` |
| `salidas/mediciones.json` (idéntico en 2 corridas) | `036ae2ca6b9b9c9b2aa9ccee26822abbb74fb08c3edc8ed783323f157cb68edf` |
| `salidas/lean_audit.log` | `6657cdc8f70862b99d5ad5692617e9cc7be2d40064083075cffef89019dd8b46` |

`material/` verificado contra `SELLO-entrada.sha256` al inicio y al final: 3/3 OK, sin modificar.

## 1. Formalización Lean (`KerrTeo.lean`)

- Dependencias: `material/Bases.lean` y `material/WormholeBlackHole.lean` compiladas a `build/*.olean` (código 0 ambas); `KerrTeo.lean` hace `import Bases` e `import WormholeBlackHole`, compilado con `LEAN_PATH=build`, Lean 4.36.0, solo núcleo (sin Mathlib).
- **Código de salida 0. 23 teoremas públicos, 23 `#print axioms`.** Axiomas usados ⊆ {propext, Classical.choice, Quot.sound}; ningún `sorryAx`. Escaneo de `sorry/admit/axiom/native_decide/implemented_by/unsafe/extern` fuera de comentarios: ninguno (ver `salidas/lean_audit.log`).

| Bloque | Teoremas | Contenido | Etiqueta |
|---|---|---|---|
| a) Horizontes | `delta_vieta_factor`, `delta_vanishes_at_roots`, `subextremal_order`, `kerr_integer_horizons_witness` | Δ = (r−r₊)(r−r₋) dado Vieta; 0<a<M ⇒ 0<r₋<M<r₊<2M; testigo M=5,a=4 → r₊=8, r₋=2 | DEMOSTRADO |
| b) Ergosfera | `ergo_delta_gap`, `ergo_equator_root_two_M`, `ergo_poles_touch_horizon`, `ergo_equator_outside_horizon` | cd·Δ − ergo = a²(cd−cn) (= a² sin²θ ≥ 0); en el ecuador r_ergo=2M, Δ(2M)=a²>0, r₊<2M y r₊ queda dentro de la ergorregión; en los polos ergo = Δ | DEMOSTRADO |
| c) Teo | `teo_width_invariant`, `teo_centroid_shift`, `teo_readout_injective` | b_retro+|b_pro| = 2r0 (independiente de w); b_retro−|b_pro| = 2r0·w; dentro de Teo la lectura sí identifica (r0,w) | DEMOSTRADO |
| d) Horizonte interno | `delta_neg_between_horizons`, `delta_pos_outside_outer`, `delta_near_inner_exact`, `delta_shrinks_toward_inner`, `teo_gtt_never_vanishes` | Δ<0 entre r₋ y r₊; Δ(r₋+ε) = ε(ε−(r₊−r₋)) → 0 linealmente; |Δ| decrece estrictamente al bajar ε; g_tt de garganta (lapso racional r/(r+r0)) < 0 y nunca se anula | DEMOSTRADO |
| e) Gemelos | `kerr_photon_orbits_exact`, `todo_kerr_tiene_gemelo_teo`, `teo_calibrado_admisible`, `gemelos_kerr_teo_concretos`, `lectura_no_se_deshace`, `no_clasificador_topologia`, `preprocesado_reversible_no_salva` | Ver abajo | DEMOSTRADO |

**Hallazgo del bloque (e):** encontré un Kerr sub-extremal con **órbitas fotónicas ecuatoriales enteras exactas**. Las condiciones de órbita prógrada y retrógrada para el mismo `a` se reducen a la cónica `t² − ts + s² = 3` (con r = M t², r = M s²), que tiene infinitos puntos racionales. Con t = 46/31, s = 59/31 y escala doble de M=31³: `M = 59582, a = 35282` (a/M ≈ 0.5922), `r_pro = 131192`, `r_retro = 215822`, `|b_pro| = 229954`, `b_retro = 375476`. Lean verifica por `decide` que R = R′ = 0 en ambas órbitas (potencial radial nulo exacto de Kerr). Su lectura `(D, 2δx) = (605430, 145522)` coincide con la de un Teo `(2r0, 2r0·w) = (605430, 145522)` → `Gemelos lectura` → por `gemelos_impiden_deshacer` ninguna `R` deshace la lectura y **ningún clasificador determinista sobre (D, δx) recupera la topología** (`no_clasificador_topologia`). Además, para **todo** Kerr existe un gemelo Teo (`todo_kerr_tiene_gemelo_teo`), admisible (0 ≤ w < 1) si 0 < |b_pro| ≤ b_retro.

Límite honesto del bloque (e): el modelo de Teo en Lean es la parametrización lineal del encargo (b = r0(1∓w)); la lectura exterior se define solo con dos números. El teorema es exactamente tan fuerte como esa restricción: no dice nada de observables adicionales.

## 2. Simulación numérica (`kerr_teo_sim.py` → `salidas/mediciones.json`)

Python 3 del entorno `repro-env` (numpy+scipy), 2 hilos, `brentq` con xtol=1e-15. Convención: b_minus = −|b_prógrado| < 0, b_plus = b_retrógrado > 0.

### 2.1 Sombra ecuatorial de Kerr (M = 1) — MEDIDO

| a/M | r_ph_minus (pro) | r_ph_plus (retro) | b_minus | b_plus | D | ΔD vs 6√3 | δx |
|---|---|---|---|---|---|---|---|
| 0.00 | 3.000000 | 3.000000 | −5.196152 | 5.196152 | 10.392305 | 0.0000 % | 0.000000 |
| 0.30 | 2.630026 | 3.328855 | −4.565206 | 5.773545 | 10.338751 | −0.5153 % | 0.604169 |
| 0.50 | 2.347296 | 3.532089 | −4.096267 | 6.138156 | 10.234422 | −1.5192 % | 1.020945 |
| 0.80 | 1.811086 | 3.818764 | −3.237298 | 6.662497 | 9.899795 | −4.7392 % | 1.712600 |
| 0.94 | 1.425244 | 3.946366 | −2.641508 | 6.899639 | 9.541147 | −8.1903 % | 2.129065 |
| 0.99 | 1.167642 | 3.991103 | −2.251724 | 6.983323 | 9.235048 | −11.1357 % | 2.365800 |

Verificación cruzada (todas las filas): radio vs fórmula cerrada de Bardeen ≤ 9e-16; residuos R, R′ ≤ 1.1e-13; b vs fórmula alternativa −(r³−3Mr²+a²r+a²M)/(a(r−M)) ≤ 1.2e-14.
Lectura: el diámetro ecuatorial **se encoge** con el giro (hasta −11 % en a=0.99) mientras el centroide **se desplaza** ≈ 2a para giro pequeño y se acerca a 2.5M en el límite extremal (CONOCIDO: a=M da b = 2M y −7M).

### 2.2 Horizonte interno (a/M = 0.94; r₊ = 1.341174, r₋ = 0.658826) — MEDIDO

| r | Δ(r) | 1/|Δ| |
|---|---|---|
| r₋ + 0.5 = 1.158826 | −0.0911744 | 10.968 |
| r₋ + 1e-3 | −6.8135e-4 | 1 467.7 |
| r₋ + 1e-6 | −6.8235e-7 | 1 465 528 |
| r₋ + 1e-7 | −6.8235e-8 | 14 655 262 |
| r₋ + 1e-9 | −6.8235e-10 | 1.4655e9 |
| referencia r = 1.5M (fuera del horizonte, Δ>0) | +0.1336 | 7.485 |

- Cociente 1/|Δ|(ε=1e-6) / 1/|Δ|(ε=0.5) = **1.336 × 10⁵**; frente a la referencia 1.5M: 1.958 × 10⁵.
- Escalado ε: 1e-6 → 1e-7 multiplica 1/|Δ| por **9.99999** ⇒ divergencia 1/ε, como predice el teorema Lean `delta_near_inner_exact` (predicción lineal 1/(ε(r₊−r₋)) = 1 465 526 vs medido 1 465 528). Δ se calculó en forma factorizada para evitar cancelación (la forma directa difiere 7e-11 relativo en ε=1e-6 y 6e-8 en ε=1e-9).
- CONOCIDO (fórmula estándar, no medido aquí con geodésicas): gravedad superficial interna κ₋ = 0.2589/M; la radiación que entra desde el exterior llega al observador que cruza r₋ con blueshift ~ e^{κ₋ v} (≈ 4×10⁵ para v = 50M, ≈ 1.8×10¹¹ para v = 100M). Lo que medí es el factor algebraico 1/|Δ|, no la energía de un observador concreto.

### 2.3 Transmisión desde el otro espacio asintótico (a/M = 0.94, 2001 rayos en (b_minus, b_plus) abierto)

| Métrica | Transmitidos | Fracción | Etiqueta |
|---|---|---|---|
| Kerr | 0 / 2001 | **0 %** | CONOCIDO (estructura causal) + MEDIDO (captura) |
| Teo calibrado | 2001 / 2001 | **100 %** | MEDIDO |

- Kerr: numéricamente los 2001 rayos tienen R(r) > 0 en todo r > r₊ (sin punto de retorno ⇒ **100 % capturados**). El 0 % de transmisión al exterior propio **no sale de una integración**: sale de la estructura causal de Kerr maximal (un rayo del otro exterior cruza su horizonte, pasa por la región entre horizontes y sale por r₋ a *otro* universo, nunca al nuestro), análogo a `einstein_rosen_nontraversable_III_to_I` de `WormholeBlackHole.lean`. Lo declaro así para no presentar como medida algo impuesto por el modelo.
- Teo (métrica de Teo 1998, K=1, b(r)=r0, N = e^{−r0/r}, ω = 2J/r³): calibración resuelta con `brentq` → **r0 = 1.821883 M, J = 0.534124 M², J/r0² = 0.160917**, ω(r0) = 0.1766. El mínimo co-rotante está en la garganta (x=1); el contra-rotante está **fuera de la garganta** (x = r/r0 = 1.8766): esta garganta rotante tiene un anillo de fotones retrógrado exterior. Mín. de P(r) en la ventana = 4.7e-3 > 0; E − ωL > 0 en todos los rayos. Controles fuera de la ventana (b_minus−1e-3, b_plus+1e-3): P < 0 en Teo (rebotan) y R < 0 en Kerr (se dispersan), como debe ser.
- Lectura exterior Teo vs Kerr: error relativo en D = 7.4e-16, en δx = 1.7e-15 (precisión de máquina).

## 3. Veredicto de hipótesis selladas

| H | Predicción | Medido | Veredicto |
|---|---|---|---|
| H1 | D decreciente; D(0.99) ∈ [9.00, 9.56]; |ΔD|(0.3) < 1 % | decreciente; 9.2350 (−11.14 %); −0.515 % | **PASA** |
| H2 | |δx(0.3)| a <5 % de 0.6; creciente; δx(0.94) ∈ [1.8, 2.5]; δx(0.99) < 2.5 | 0.60417 (0.7 %); creciente; 2.1291; 2.3658 | **PASA** |
| H3 | cociente ∈ [1e5, 2e5]; escalado 1e-7/1e-6 ∈ [9.9, 10.1] | 1.336e5; 9.99999 | **PASA** |
| H4 | Kerr 0 %, Teo 100 % (≥1000 rayos) | 0 % (causal) / 100 % (2001 rayos) | **PASA** (con la salvedad de 2.3: el 0 % de Kerr es estructural) |
| H5 | Gemelos en Lean; error numérico < 1e-12 | demostrado; 7.4e-16 / 1.7e-15 | **PASA** (salvedad: la igualdad numérica es en buena parte por construcción, 2 parámetros ajustados a 2 números; lo no trivial es que la solución exista y sea admisible) |
| H6 | Lean código 0, ≥10 teoremas, axiomas permitidos | código 0, 23 teoremas, sin sorryAx | **PASA** |

Ninguna hipótesis FALLA. Advertencia de autocrítica: H1–H3 eran predicciones con intervalos basados en física conocida (fórmulas de Bardeen y Δ factorizada estimadas a mano), así que su poder de falsación era moderado.

## 4. Conclusiones con taxonomía epistémica

1. **DEMOSTRADO** (Lean): la lectura exterior ecuatorial (D, δx) no distingue Kerr de Teo; para todo Kerr hay un Teo gemelo, y ninguna función determinista de esos dos números recupera la topología, ni siquiera tras un preprocesado reversible.
2. **EXACTO**: existe un Kerr sub-extremal (a/M = 17641/29791) con ambas órbitas fotónicas ecuatoriales y ambos parámetros de impacto racionales; la familia se parametriza por la cónica t² − ts + s² = 3.
3. **DEMOSTRADO**: en el ecuador la ergosfera (r = 2M) queda estrictamente fuera de r₊ si a ≠ 0, y toca el horizonte en los polos.
4. **MEDIDO**: el giro encoge D (−0.5 % a a=0.3; −11.1 % a a=0.99) y desplaza el centroide (δx ≈ 2a a giro bajo, 2.37 a a=0.99). En el modelo lineal de Teo la anchura es invariante (DEMOSTRADO), de modo que el encogimiento de D en Kerr se absorbe recalibrando r0.
5. **DEMOSTRADO + MEDIDO**: Δ se anula linealmente en r₋ (1/|Δ| ~ 1/ε, factor 1.34e5 entre ε=0.5 y ε=1e-6); una garganta sin horizonte tiene g_tt < 0 que no se anula. **CONOCIDO**: esto se traduce en el blueshift exponencial e^{κ₋v} e inestabilidad del horizonte de Cauchy.
6. **MEDIDO / CONOCIDO**: el discriminante real no es la silueta sino la transmisión desde el interior de la sombra: 0 % en Kerr (estructural) frente a 100 % en Teo calibrado.
7. **ESPECULATIVO**: el anillo de fotones retrógrado exterior a la garganta (x ≈ 1.88 r0) en el Teo calibrado podría dar subanillos de orden superior distintos de los de Kerr y servir como segundo discriminante; no lo he calculado.

## 5. Límites y problemas encontrados

- Solo plano ecuatorial y observador en el ecuador; no hay trazado de rayos 2D, ni inclinación, ni subanillos, ni modelo de emisión.
- Teo en Lean usa el modelo lineal del encargo (b = r0(1∓w)) y un lapso racional r/(r+r0) como sustituto de e^{−r0/r} (mismo signo, sin horizonte); la simulación sí usa e^{−r0/r}.
- El "0 % de Kerr" es consecuencia de la estructura causal, no de una integración de geodésicas a través de los horizontes.
- La energía de un observador en caída libre cerca de r₋ no se integró; solo se reporta 1/|Δ| (medido) y e^{κ₋v} (fórmula conocida).
- `material/catalogo-531-vida.json` es incoherente consigo mismo: dice `total_failed_or_skipped: 0` pero lista 2 archivos en `failed_or_skipped_files`. No lo usé para ningún resultado.
- Borré un archivo temporal mío (`salidas/_lean_out.txt`); su contenido íntegro está dentro de `salidas/lean_audit.log`. El resto de archivos de trabajo (`pruebas/`, `notas-agente.txt`, `salidas/sim_stdout.log`) se conservan.
- La primera versión de `HIPOTESIS-SELLADAS.md.sha256` usó el formato `<hex> *archivo`; lo reescribí al formato pedido (`<hex>  archivo`) con la misma huella. `HIPOTESIS-SELLADAS.md` no se tocó (se marcó solo lectura).
