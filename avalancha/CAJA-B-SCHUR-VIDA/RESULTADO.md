# RESULTADO — Caja B: Horizonte finito, Schur, Page/Hayden-Preskill y regla prudente

Estado: **COMPLETO** (2026-12-19). Modelo: claude-opus-5-5.

- Hipótesis selladas: `HIPOTESIS-SELLADAS.md`, huella `009a1f8499493c3e53d1b893a37873e5bd9885914a7317e24407691e4e5b8f38` (verificada con `sha256sum -c` al final: OK; no se editó tras sellar).
- `material/`: sin modificar. `SELLO-entrada.sha256` verificado al final: 5/5 OK.
- Taxonomía: `DEMOSTRADO` (Lean, núcleo), `EXACTO` (identidad algebraica verificada a precisión de máquina), `MEDIDO` (estimación Monte Carlo con semilla fija), `CONOCIDO` (literatura, no verificado aquí), `ESPECULATIVO`.

---

## 1. Formalización Lean 4.36.0 — `HorizonSchurVida.lean`

Compilación: los 4 módulos de `material/` → `build/*.olean` (`lean -j1 -o`), todos con código 0.
Luego `LEAN_PATH=build lean.exe HorizonSchurVida.lean` → **código de salida 0**.
Auditoría completa en `salidas/lean_audit.log`:

| Métrica | Valor |
|---|---|
| Teoremas públicos | **21** (todos con `#print axioms`) |
| `sorry/admit/axiom/native_decide/implemented_by/unsafe/extern` fuera de comentarios | **ninguno** |
| Axiomas usados | solo `propext`, `Classical.choice`, `Quot.sound` (uno: `gaussian_three_modes_example`, sin axiomas) |
| Imports | `MeasuredBlock`, `SafeRound`, `ReversibleAffineXor`, `WormholeBlackHole` |

### Teoremas y qué componen — `DEMOSTRADO`

**(a) Diario tras horizonte finito (`MeasuredBlock.capacity`, `radixStep`, `radixInverse`)**
- `diary_no_injective_recovery`: si `M_obs < N_diary` no existe recuperación inyectiva (palomar).
- `diary_token_lower_bound`: si (salida `< M`, ficha `< 2^k`) distingue los `N` estados ⇒ `N ≤ 2^k · M` (empaquetado con `radixStep` + `capacity`).
- `diary_token_sufficient`: si `N ≤ 2^k · M` y `M > 0`, una ficha de `k` bits basta con reconstrucción exacta `obs + M·tok = i` (`radixInverse`).
- `diary_token_examples`: mínimos exactos `N=5, M=4 → k=1`; `N=1024, M=128 → k=3`.
- `diary_five_needs_one_bit`: todo protocolo inyectivo para `N=5, M=4` necesita `k ≥ 1`.
- `block_readout_needs_one_bit`: `impossibleWithoutIndex` + `exactC (m=1)`: sin índice no hay inversa; con índice `< 2` (1 bit) la reconstrucción es exacta.

**(b) Scrambling reversible de 0 ancillas (`ReversibleAffineXor`) vs traza (`WormholeBH`)**
- `scrambler_73_36_bijective`: `F k 73 36` (`a = 2·36+1`) es biyección exacta de `[0,2^k)` con inversa `deshacerFFamilia k 36`, ∀ `k ≥ 1`.
- `scrambler_incompressible`: cualquier lectura que distinga el registro mezclado necesita `≥ 2^k` salidas (inyectividad de `F` + `capacity`): no hay pérdida de información global.
- `scrambler_vs_trace_purity`: en el mismo enunciado, inversa exacta del scrambler **y** pureza global TFD `= Z²` **y** pureza reducida `< Z²` (`tfd_global_purity_eq_Z_sq`, `tfd_reduced_purity_strictly_mixed`).

**(c) Schur gaussiano para N modos (`WormholeBH.schur_det_le_product` extendido)**
- `mode_le`, `mode_eq_iff`: caso 2×2 por modo.
- `detSchur_pos`, `gaussian_modes_schur_le`: `∏(a_i c_i − b_i²) ≤ ∏ a_i c_i` para modos definidos positivos.
- `gaussian_modes_eq_of_uncoupled`: igualdad si todos los `b_i = 0`.
- `gaussian_modes_strict_iff`: **reducción estricta ⇔ ∃ i, b_i ≠ 0** (para N modos arbitrarios, lista finita).
- `gaussian_three_modes_example`: `[(2,0,3),(5,2,1),(1,0,1)]` → `6 < 30`.

**(d) Regla prudente (`Vida.SafeRound`)**
- `prudent_no_universal_improvement`: si la propuesta `p` es el redondeo entero del punto medio de dos verdades de la banda (perfil local `v` y perfil con aporte del otro lado `w`, ambos con suma `= l`), entonces para toda corrección `q` en la caja existe una verdad compatible donde `q` **no** reduce la pérdida cuadrática; ninguna `q` mejora todas las verdades; abstenerse da cambio `0` (vía `twins` con `k = 0`).
- `prudent_abstain_iff`: composición `twins → restrict → safe_iff`: existe corrección que no empeora ninguna verdad compatible ⇔ `floorCost k l p b ≤ 0`.
- `astro_ambiguity_instance`: `p=(3,3,1,1)`, `v=(2,2,2,2)`, `w=(4,4,0,0)`, `m=10`, banda `[8,10]`: los tres en la banda; ninguna corrección mejora todas las verdades; imponer el perfil local cuando la verdad es la del otro lado empeora la pérdida en **+12** (de 4 a 16).
- `fin4_cases` (auxiliar).

**(e) Enlace**: `other_side_no_signaling` (= `quantum_no_signaling_unitary`): una unitaria local del otro lado no cambia el estado reducido del observador.

Límite: son implicaciones exactas sobre modelos discretos/enteros; **no** prueban nada sobre agujeros negros reales.

---

## 2. Simulación — `schur_page_sim.py` → `salidas/mediciones.json`

Entorno: Python 3.11.9, numpy 2.3.5, scipy 1.16.3, 2 hilos, sin red, semilla `20261219`, `complex128`.
Tiempo: 0.24 s. Dos ejecuciones dieron cifras idénticas. Huella de `mediciones.json`: `53d534a1b428a6be9929cf3c5dc6f1144f4d68ad577106b5333505a58c25c67e`. Consola en `salidas/sim_stdout.log`.

### 2.1 Curva de Page (N = 8 qubits, 64 estados Haar) — `MEDIDO` / `EXACTO`

| k | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| ⟨S(k)⟩ medido (bits) | 0 | 0.9928 | 1.9607 | 2.8285 | 3.2814 | 2.8215 | 1.9579 | 0.9916 | 0 |
| Page analítica (bits) | 0 | 0.9916 | 1.9578 | 2.8226 | 3.2819 | 2.8226 | 1.9578 | 0.9916 | 0 |
| desv. típica | 0 | 0.0068 | 0.0149 | 0.0255 | 0.0337 | 0.0265 | 0.0138 | 0.0070 | 0 |

- `max_k |⟨S⟩ − Page| = 0.0059` bits — `MEDIDO`.
- `S(primeros k) − S(últimos 8−k)` (complemento): máx `1.8e-15` bits en las 64 realizaciones — `EXACTO` (pureza).
- `S(primeros k) − S(primeros 8−k)` (lectura literal de la curva, subsistemas distintos): máx **0.0752** bits por realización; en la curva promedio 0.0070 bits — solo simetría estadística — `MEDIDO`.
- `S(0) = S(8) = 0` exacto.

### 2.2 Hayden-Preskill (64 unitarios Haar de 5 qubits) — `MEDIDO` / `EXACTO`

| δk qubits nuevos | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---|---|---|---|---|---|
| ⟨I(R_ref ; R_old ∪ R_new)⟩ (bits) | 0.0000 | 1.4105 | 1.8653 | 1.9691 | 1.9940 | 2.0000 |
| mínimo | 0.0000 | 1.3581 | 1.8196 | 1.9576 | 1.9850 | 2.0000 |
| desv. típica | 0 | 0.0225 | 0.0137 | 0.0057 | 0.0030 | 0 |

- δk=0: `|I| ≤ 1.8e-15` (no-señalización: U no toca R_ref ni R_old) — `EXACTO`.
- δk=5: `|I − 2| ≤ 8.9e-16` (todo recogido: estado global puro) — `EXACTO`.
- Monótona en todas las realizaciones (incremento mínimo 0.00107 bits) — `MEDIDO` (y `CONOCIDO`: desigualdad de procesamiento de datos).
- Con la radiación antigua, ~2 qubits nuevos (1 más que el diario) recuperan > 93 % de los 2 bits; con 3 qubits > 98 % — `MEDIDO`, coherente con Hayden-Preskill (`CONOCIDO`).

### 2.3 Complemento de Schur gaussiano (cadena armónica, ω₀=1, κ=1, extremos libres, ħ=1) — `EXACTO` / `MEDIDO`

| M | err. rel. Schur `det Σ` | `max|ν_total − ½|` | `min ν_R` | S(R) bits | S(L) bits | det Σ_R | det(Σ_R/L) Schur |
|---|---|---|---|---|---|---|---|
| 4 | 0 | 4.4e-16 | 0.500002 | 0.08718 | 0.08718 | 6.53e-02 | 5.99e-02 |
| 8 | 1.8e-15 | 1.1e-15 | 0.500000 | 0.08076 | 0.08076 | 4.06e-03 | 3.75e-03 |
| 16 | 1.8e-15 | 1.2e-15 | 0.500000 | 0.08065 | 0.08065 | 1.59e-05 | 1.47e-05 |
| 32 | 3.7e-15 | 1.9e-15 | 0.500000 | 0.08065 | 0.08065 | 2.42e-10 | 2.24e-10 |

- Identidad `det Σ = det Σ_L · det(Σ_R − Σ_RL Σ_L⁻¹ Σ_LR)`: máximo error relativo **3.7e-15** — `EXACTO`.
- `det Σ = 4^{-M}` (estado puro) con error relativo ≤ 1.7e-14; todos los `ν_total = ½` — `EXACTO`.
- `S(L) = S(R)` (pureza) y `det(Schur) < det Σ_R` en todos los M (condicionar en L reduce la incertidumbre de R; versión matricial de (c)) — `MEDIDO`.
- `S(R)` **disminuye** ligeramente con M y satura en ≈ 0.08065 bits (ley de área en cadena masiva) — `MEDIDO`.

---

## 3. Veredicto de hipótesis selladas

| Hip. | Predicción | Medido | Veredicto |
|---|---|---|---|
| H1a | `max_k |S(k)−S(8−k)| < 1e-10` en cada realización | 0.0752 bits (S(j) = primeros j qubits) | **FALLA** |
| H1b | ⟨S(4)⟩ ∈ [3.20, 3.35] | 3.2814 | PASA |
| H1c | `|⟨S⟩ − Page| < 0.05` ∀k | 0.0059 | PASA |
| H1d | S(0)=S(8)=0 (<1e-10) | 0 | PASA |
| H2a | I(δ=0) = 0 (<1e-10) | 1.8e-15 | PASA |
| H2b | I(δ=5) = 2 (<1e-10) | 8.9e-16 | PASA |
| H2c | ⟨I(δ=1)⟩ ∈ [1.0, 1.9] | 1.4105 | PASA |
| H2d | ⟨I(δ=2)⟩ ≥ 1.85 | 1.8653 | PASA (margen 0.015) |
| H2e | monótona por realización | sí (mín. Δ = 0.00107) | PASA |
| H3a | err. rel. Schur < 1e-9 | 3.7e-15 | PASA |
| H3b | ν_total = ½ (<1e-8), ν_R ≥ ½ − 1e-10 | 1.9e-15; min ν_R − ½ ≥ −1.1e-15 | PASA |
| H3c | S(R) > 0 **y no decreciente** en M | > 0 sí, pero 0.08718 → 0.08076 → 0.08065 → 0.08065 (decrece) | **FALLA** |
| H3d | S(R, M=32) < 2 bits | 0.08065 | PASA |
| H4a | compila código 0, ≥10 teoremas, sin prohibidos | 0, 21, ninguno | PASA |
| H4b | axiomas ⊆ {propext, Classical.choice, Quot.sound} | sí | PASA |
| H4c | k mínimos: (5,4)→1, (1024,128)→3 | demostrado (`diary_token_examples`) | PASA |

Notas sobre las FALLAS (sin reinterpretarlas):
- **H1a**: tal como la escribí, `S(k)` y `S(8−k)` son entropías de los primeros k y de los primeros 8−k qubits, subsistemas que no son complementarios; la diferencia por realización llega a 0.075 bits. La identidad exacta que yo tenía en mente es la del complemento, que sí se cumple a 1.8e-15 (registrada aparte en `mediciones.json`), pero eso no rescata la hipótesis tal como quedó sellada.
- **H3c**: la entropía de la mitad de la cadena no crece con M; baja levemente desde M=4 y satura (efecto del borde libre a M pequeño). La parte "S(R) > 0" sí se cumple.

---

## 4. Conclusiones con taxonomía epistémica

1. `DEMOSTRADO` — Sin ficha, un canal con `M < N` salidas no recupera inyectivamente un diario de `N` estados; con ficha de `k` bits es posible **si y solo si** `N ≤ 2^k·M` (cota inferior y construcción explícita).
2. `DEMOSTRADO` — `F k 73 36` es una evolución reversible exacta de 0 ancillas: conserva la cardinalidad y no admite compresión; la pérdida de pureza aparece solo al **trazar** un subsistema (TFD: `Tr ρ_R² < Z²`).
3. `DEMOSTRADO` — Para N modos gaussianos 2×2 independientes, el determinante condicionado es `≤ ∏ a_i c_i`, con desigualdad estricta ⇔ algún `b_i ≠ 0`.
4. `DEMOSTRADO` — Si la propuesta es el punto medio entero de un perfil local y uno con aporte del otro lado, ninguna corrección mejora todas las verdades compatibles; abstenerse garantiza cambio 0; en la instancia concreta, forzar el perfil local cuesta +12 en el peor caso. La corrección segura existe ⇔ `floorCost ≤ 0`.
5. `EXACTO` — Identidad de Schur del determinante (≤ 3.7e-15), pureza gaussiana (`ν = ½`), `S(A) = S(Ā)` en estados puros (≤ 1.8e-15), `I = 0` en δ=0 e `I = 2` en δ=5 en Hayden-Preskill.
6. `MEDIDO` — Curva de Page de 8 qubits coincide con la fórmula de Page a 0.006 bits; Hayden-Preskill recupera 1.41 / 1.87 / 1.97 bits con 1 / 2 / 3 qubits nuevos.
7. `CONOCIDO` — Fórmula de Page (1993), protocolo de Hayden-Preskill (2007), ley de área en cadenas armónicas con masa.
8. `ESPECULATIVO` — Que estos modelos de juguete (8–10 qubits, cadenas de ≤ 32 modos, enteros de 4 componentes) describan cuantitativamente un horizonte astrofísico real. No se afirma.

## 5. Archivos

- `HIPOTESIS-SELLADAS.md`, `HIPOTESIS-SELLADAS.md.sha256`
- `HorizonSchurVida.lean`, `build/*.olean` + `build/*.log`
- `schur_page_sim.py`, `salidas/mediciones.json`, `salidas/sim_stdout.log`, `salidas/lean_audit.log`
