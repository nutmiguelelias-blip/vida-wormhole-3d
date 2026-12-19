# Agujero Negro, Agujero Blanco y Agujero de Gusano — Validación en Lean 4, GR, Cuántica y Physika 0.2.0

**Fecha:** 2026-12-19
**Carpeta maestra nueva (originales intactos):** `D:\antigravity-trabajo\agujero-negro-wormhole-lean-20261219\`
**Predicción sellada previa:** `PREDICCION-SELLADA.md` · SHA-256 `59e3dc13566c130f55b566964e387f8ec2707fda63d0a554870a5cb9d6b05d18` (coincide al cierre: `True`).
**Uso de disco del proyecto:** `< 1 MB` (`0.26 MB` antes de PNGs, `0.78 MB` total aprox.; `D:` tenía `4.12 GB` libres).

---

## 1. Lo útil traído de los hilos fijados (`pin`)

| Hilo / carpeta origen (no modificados) | Pieza reutilizada con rigor | Qué NO se extrapoló |
|---|---|---|
| `D:\VIDA-M87-Universe-2-20261217` | `Universe2.lean` (31 teoremas condicionales en Lean `4.37.0-rc1`), `Bases/Enlace/Grid` (35 decl. en `4.36.0`), `CONTROL-ESPECTRAL.md` (colisión exacta `532/(266/275) = 590/(59/55) = 550 nm`), `Analisis-U2.md`. | No se afirma detección de antiuniverso ni señal óptica del EHT. |
| `D:\vf-m87-cine-20261216` | Motor `physika 0.2.0` (`Jolt 5.7.0`), protocolo de 73 rotores (`rotores.py`), contraste de barreras/dimensiones (`dimensiones.py`), modelo cuántico de marcador y entorno (`cuantica.py`). | `physika` es newtoniano (cuerpos rígidos): no resuelve ecuaciones de Einstein ni cuántica. |
| `D:\antigravity-trabajo\nvidia-1650-vida-steroids-20261217` | `RELEVO-V041-Y-AVALANCHA.md` (complemento de Schur por bloques, sin mezclar metáforas con física teórica) y estilo puro Lean `4.36.0` de `lean/antivida_hadamard_duality.lean`. | Prohibido mezclar heurísticas de cuantización LLM con relatividad. |
| `D:\antigravity-trabajo\peso-de-la-informacion` | Cota de Landauer y disciplina de predicción sellada SHA-256 previa a simular. | — |

---

## 2. Respuesta científica directa a la pregunta central

> **«¿Cómo viene la materia o luz del otro lado [wormhole]? ¿Es el agujero negro los dos al mismo tiempo?»**

1. **En Schwarzschild maximalmente extendido (Kruskal-Szekeres) — DEMOSTRADO en Lean 4 + CALCULADO:**
   - Matemáticamente **sí contiene a la vez** un agujero negro (Región II, `U>0, V>0`), un agujero blanco (Región IV, `U<0, V<0`), nuestro universo (Región I, `U<0, V>0`) y un segundo universo (Región III, `U>0, V<0`), unidos por el puente de Einstein-Rosen. La inversión temporal `T ↦ -T` (`(U, V) ↦ (-V, -U)`) **preserva `U·V = T² - X²`**, fija I y III e **intercambia exactamente II ↔ IV**.
   - **Pero NO transmite luz ni materia desde «el otro lado» (III) hacia «nuestro lado» (I):** toda curva causal futura tiene `ΔU ≥ 0` y `ΔV ≥ 0`, de modo que `U > 0` nunca puede volver a `U < 0`. De `200` curvas causales futuras lanzadas desde III: **`0/200`** alcanzaron I, **`0/200`** alcanzaron IV, **`158`** chocaron contra la singularidad futura en II, **`1`** entró en II camino a `UV=1` (corte en caja `U=25.004`, `UV=0.652`), y **`41`** escaparon hacia III.
   - **¿Qué SÍ puede salir hacia nuestro lado en Kruskal?** Solo curvas que nacen en el **agujero blanco (IV)** (`50/100` llegaron a I y `50/100` a III; además `40/100` entraron en II). Y observadores de I y III **sí pueden encontrarse dentro de II** (sin poder regresar a ninguno de los exteriores).
   - **Aviso astrofísico:** un agujero negro real formado por colapso estelar (Oppenheimer-Snyder) cubre III y IV: no contiene ese segundo universo ni un agujero blanco.

2. **En un agujero de gusano atravesable (Morris-Thorne / Ellis-Bronnikov) — DEMOSTRADO en Lean 4 + CALCULADO:**
   - **Aquí sí cruzan luz y materia** suavemente de `ℓ < 0` a `ℓ > 0` siempre que `b < r0` (`50/50` rayos transmitidos para `b ∈ [0, 0.999]`, `50/50` reflejados para `b ∈ [1.001, 4.0]`; residuo energético `≤ 7.65×10⁻¹³`; deflexión fuerte verificada por cuadratura regularizada vs DOP853 con error máximo `1.62×10⁻⁷ rad`).
   - **El precio obligatorio (teorema `morris_thorne_flareout_violates_NEC`):** en cualquier garganta estática esférica `b(r0) = r0` con `Φ'` finito, el término de corrimiento `Φ'` se cancela exactamente y `b'(r0) < 1` **obliga** a `ρ + p_r < 0` (violación de la Condición de Energía Nula, materia exótica).
   - **Cómo distinguir sombra de BH vs gusano:** incluso escalando `r0 = 3√3 M ≈ 5.196152 M` (mismo borde aparente de sombra), Ellis-Bronnikov ilumina el interior (`50/50` rayos desde `ℓ < 0` cruzan `b < b_crit`) mientras Schwarzschild tiene `0/50` transmisión III→I. Y si se observa **solo una longitud de onda** sin conocer `g`, el par `(λ_em, g)` queda degenerado (`532/(266/275) = 590/(59/55) = 550 nm`, residuo `0.0 nm`).

3. **En mecánica cuántica bilateral (TFD / ER=EPR) — DEMOSTRADO en Lean 4 (`ℤ[i]`) + CALCULADO:**
   - El estado `|TFD(β)⟩` es **globalmente puro** (`Tr(ρ_LR²) = 1`, err `6.66×10⁻¹⁶`), pero cada lado aislado es **estrictamente térmico/mezclado** (`Tr(ρ_R²) < 1`, err `5.55×10⁻¹⁶`, `S(0) = ln 2`) y cumple `(H_R - H_L)|TFD⟩ = 0` (flujo temporal opuesto).
   - **Espejo cuántico de la no-travesabilidad (No-Señalización):** demostrado en Lean 4 para **toda** unitaria local y **todo** canal CPTP de Kraus en `L`; verificado sobre `500` unitarias Haar `SU(2)` (`≤ 7.95×10⁻¹⁶`) y `50` canales CPTP (`≤ 1.26×10⁻¹⁵`) en `βΔ ∈ {0, 1, 2}`.
   - **Solo un acoplamiento bilateral explícito no-local (`exp(i g Z_L Z_R)`, tipo Gao-Jafferis-Wall)** transmite señal entre `L` y `R`: con `g = 0` el cambio es `0.0`; con `g = π/4` tras `R_x(π/2)_L`, la señal emerge en **`⟨X_R⟩ = -sech(βΔ/2)`** (`-1.0000` en `βΔ=0`, `-0.8868` en `βΔ=1`, `-0.6481` en `βΔ=2`), **no** en `⟨Y_R⟩ = 0.0`.
   - **Complemento de Schur (`RELEVO-V041`):** `I(L;R) = 0.5 ln(det A · det C / det M) = -0.5 ln(1 - ρ²)` verificado con error `≤ 6.66×10⁻¹⁶`, cero únicamente cuando `B = 0`.

4. **En `physika 0.2.0` (Jolt 5.7.0, análogo mecánico newtoniano):**
   - `P1` (pared estática en `z = 0`, 25 sondas `v_z ∈ [1, 10] m/s`): `0/25` cruces en `substeps=1` (`max z = -0.292 m`) y `0/25` en `substeps=16` (`max z = -0.396 m`).
   - `P2` (anillo de 24 bloques, `r0 = 1.50 m`, `a_p = 0.20 m`, holgura `1.30 m`): `11/11` cruces para `b ∈ [0, 1.25] m` (`z_fin = +5.00 m`); `0/7` cruces en el borde `b ∈ [1.375, 2.125] m`; y las sondas `b ≥ 2.25 m` pasan por fuera del aro exterior (`r_ext = 2.10 m`).
   - `P3` (73 pares contrarrotativos `+Ω(r)` / `-Ω(r)`, 241 cuadros): asimetría `|φ_R + φ_L|` de `3.55×10⁻¹⁵ rad` (`substeps=1`) y `1.78×10⁻¹⁵ rad` (`substeps=16`); deriva de fase absoluta de `2.03×10⁻⁶` (`s=1`) a `3.37×10⁻⁵ rad` (`s=16`), replicando el mismo efecto de acumulación FP32 visto en `vf-m87-cine-20261216`.

---

## 3. Contraste honesto con `PREDICCION-SELLADA.md` (incluidos los fallos)

| ID | Criterio sellado | Resultado real | Veredicto |
|---|---|---|---|
| **L1** | Lean `4.36.0`, código 0, 0 tokens prohibidos, 100 % axiomas estándar | `OK 1/3`, `OK 2/3`, `OK 3/3` (**42/42** declaraciones `#print axioms` dentro de `{propext, Classical.choice, Quot.sound}`) | **CUMPLE** |
| **L2** | Cobertura formal de Kruskal, Morris-Thorne/Ellis, Cuántica/No-Signaling/GJW/Schur y Óptica | 42 teoremas verificados en `lean/WormholeBlackHole.lean` | **CUMPLE** |
| **G1** | Kruskal III→I: `0/200` cruces | `0/200` a I, `0/200` a IV (`158` singularidad II, `1` camino a II, `41` en III) | **CUMPLE** |
| **G2** | Agujero blanco IV→I y IV→III; II atrapa `100 %` | `50/100` a I, `50/100` a III, `100/100` en II → singularidad | **CUMPLE** |
| **G3** | Ellis-Bronnikov: `100 %` cruza `b<1`, `100 %` refleja `b>1`, err `E < 10⁻¹⁰`, deflexión `< 10⁻⁵` | `50/50`, `50/50`, err `E = 7.65×10⁻¹³`, err deflexión `= 1.62×10⁻⁷ rad` | **CUMPLE** |
| **G4** | Sombra igualada `r0=3√3 M` vs flujo interior + colisión `532/590 → 550 nm` | `50/50` Ellis vs `0/50` Schw; residuo espectral `0.0 nm` | **CUMPLE** |
| **G5** | Schw `Δt > 3 Δτ` en `r = 2.001 M`; Ellis `Δt = Δτ = 20` | Schw `Δt = 56.527`, `Δτ = 33.700` (**razón `1.677` < 3**; en `2.0001 M` sube a `61.133`). Ellis nulo tiene `Δt = Δλ = 20` y `Δτ = 0` (ninguna curva física tiene `Δt = Δτ = 20` si `Δℓ = 20`). | **FALLA** (se conserva intacto) |
| **Q1** | TFD pureza global `1`, reducida exacta, `S > 0` (`S(0)=ln 2`) | err global `6.66×10⁻¹⁶`, err reducida `5.55×10⁻¹⁶`, `S(0)=ln 2` | **CUMPLE** |
| **Q2** | No-señalización `< 10⁻¹⁴` en `500` `SU(2)` + `50` CPTP Kraus | max `7.95×10⁻¹⁶` (unitarias) y `1.26×10⁻¹⁵` (Kraus) | **CUMPLE** |
| **Q3** | `H_R-H_L` aniquila, `H_R+H_L` no, `<ZZ>=1`, `<XX>=sech(βΔ/2)` | `0.0`, `≥ 0.268`, err `4.44×10⁻¹⁶`, err `3.33×10⁻¹⁶` | **CUMPLE** |
| **Q4** | GJW: `g=0 ⇒ |Δ<Y_R>|=0`; `g=π/4 ⇒ |Δ<Y_R>| > 0.5` | `|Δ<Y_R>| = 0.0` (exacto). Post-hoc: la señal real emerge en **`⟨X_R⟩`** (`1.0000`, `0.8868`, `0.6481`), verificado también en Lean. | **FALLA** (observable equivocada en la predicción sellada) |
| **Q5** | Schur / mutua información `< 10⁻¹⁴` | err `6.66×10⁻¹⁶`, cero solo en `ρ = 0` | **CUMPLE** |
| **P1** | Physika pared `z=0`: `0/25` cruces (`s=1, 16`) | `0/25` (`s=1`) y `0/25` (`s=16`) | **CUMPLE** |
| **P2** | Physika garganta `r0=1.50 m`: `b≤1.20` cruzan, `1.40≤b≤2.20` no | `inner_ok = True`, `rim_ok = True` | **CUMPLE** |
| **P3** | Physika 73 pares contrarrotativos: `|φ_R+φ_L| < 10⁻⁴ rad` | `3.55×10⁻¹⁵` (`s=1`) y `1.78×10⁻¹⁵` (`s=16`) | **CUMPLE** |

**Resumen:** `13 / 15` criterios sellados cumplidos, `2 / 15` fallos honestos (`G5` y `Q4`) documentados sin reajustar la predicción sellada.

---

## 4. Archivos reproducibles generados

- `PREDICCION-SELLADA.md` + `PREDICCION-SELLADA.md.sha256`
- `lean/WormholeBlackHole.lean` + `AUDITORIA-LEAN.txt`
- `sim/gr_wormhole.py` → `evidencia/gr_wormhole.json`
- `sim/quantum_er_epr.py` → `evidencia/quantum_er_epr.json`
- `sim/physika_throat_bench.py` → `evidencia/physika_throat_bench.json`
- `plots/generar_figuras.py` → `fig1_kruskal_causal.png`, `fig2_ellis_wormhole.png`, `fig3_quantum_tfd_gjw.png`, `fig4_physika_and_summary.png`
