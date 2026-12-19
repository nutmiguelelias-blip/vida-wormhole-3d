# RESULTADO — Caja C: Subanillos relativistas y contraste ciego EHT M87* 2017

**Estado: FINAL** (2026-12-19).
Hipótesis selladas antes de calcular: `HIPOTESIS-SELLADAS.md`, huella
`2d3b51d231bc82bf36ec1f17cb136e19b8b87fe1942239382bdf577988f2f0af` (`HIPOTESIS-SELLADAS.md.sha256`).
No he modificado `material/` (las dependencias se compilaron hacia `build/`).

Archivos: `SubringsEHT.lean`, `build/Bases.olean`, `build/WormholeBlackHole.olean`,
`salidas/lean_audit.log`, `subrings_eht_sim.py`, `salidas/mediciones.json`, `salidas/sim_stdout.log`.

Reproducir:
```
"D:/elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe" -j1 -o build/Bases.olean material/Bases.lean
LEAN_PATH=build lean.exe -j1 -o build/WormholeBlackHole.olean material/WormholeBlackHole.lean
LEAN_PATH=build lean.exe -j1 SubringsEHT.lean
"D:/vf-m87-cine-20261216/repro-env/Scripts/python.exe" -B subrings_eht_sim.py
```

## 1. Formalización Lean 4.36.0 (`SubringsEHT.lean`) — DEMOSTRADO

`lean.exe` sale con **código 0**; **22 teoremas públicos**; ningún `sorry/admit/axiom/native_decide/
implemented_by/unsafe/extern` fuera de comentarios. `#print axioms`: todos dentro de
`{propext, Quot.sound}` (`testigo_giro` sin axiomas). Ninguno usa `Classical.choice`. Log: `salidas/lean_audit.log`.
Importa `Bases` (usa `Gemelos`, `Deshace`, `gemelos_impiden_deshacer`) y `WormholeBlackHole` (usa `WormholeBH.CInt`).

| Bloque | Teoremas | Contenido (todo en `Int` exacto) |
|---|---|---|
| a) Jerarquía | `subanillo_mas_estrecho`, `subanillo_dos_pasos`, `suma_parcial_telescopica`, `suma_parcial_acotada`, `escalera_decreciente` | `0<p<q`, `0<w₁`, `q·w₁ ≤ p·w₀` ⇒ `w₁<w₀`; `q²·w₂ ≤ p²·w₀`; `(q−p)·S_N + p·w_N ≤ q·w₀` y `(q−p)·S_N < q·w₀` para todo N |
| b) Relleno del nulo | `visNulo_resta`, `relleno_eleva_minimo`, `relleno_nulo_exacto`, `relleno_hipotesis_encargo`, `nulo_rompe_gemelos`, `nulo_inyectivo`, `flujo_total_gemelos` | `V(e)−V(0) = e·(V_core−V_ring) > 0`; con `V_ring=0 ∨ |V_ring|<V_core` sube estrictamente; `0` y `e>0` **no** son `Gemelos` en el nulo (incluso es inyectivo); en cambio el flujo total (línea base cero) **sí** los hace `Gemelos` y nada lo deshace |
| c) Fase de cierre | `cierre_invariante`, `cierre_cancela_estaciones`, `errores_invisibles_al_cierre` | `(φij+ei−ej)+(φjk+ej−ek)+(φki+ek−ei) = φij+φjk+φki` para cualquier `ei,ej,ek` |
| d) Giro 180° | `cierre_antisimetrico`, `cierre_distingue_giro`, `amplitudes_invariantes_giro`, `bispectro_giro`, `solo_amplitudes_gemelos`, `bispectro_rompe_gemelos`, `testigo_giro` | fases → −fases invierte la fase de cierre; `|V|²` idéntico tras conjugar; bispectro girado = conjugado; solo amplitudes ⇒ `Gemelos` (irrecuperable); con `Im B ≠ 0` el bispectro rompe los `Gemelos`; testigo concreto verificado por `decide` |

Límite: son implicaciones sobre modelos escalados a enteros, no afirmaciones sobre M87*.

## 2. Subanillos: cocientes eps_{n+1}/eps_n frente a e^{-π} = 0.04321391826377226

Definición: α = φ_total − π; eps_n = |b_n − b_c|/b_c con α(b_n) = nπ. Raíces con `brentq`
(xtol 1e-15, rtol 8.9e-16 en log del parámetro). Cada rama se calculó con **dos métodos independientes**
(cuadratura `scipy.integrate.quad` con sustituciones regularizantes, y forma cerrada elíptica: Darwin para
Schwarzschild, 2K(r0/b) para EB reflejada, 2kK(k) para EB transmitida). Diferencia relativa entre métodos:
≤ 2.3e-13 (Schwarzschild n=4), ≤ 4e-15 en EB; residuo |α−nπ| en la raíz ≤ 9e-14. — **MEDIDO**
(la cuadratura de Schwarzschild emitió avisos `IntegrationWarning` de redondeo/subdivisiones; la
coincidencia con Darwin a ≤2.3e-13 indica que no afectan al resultado).

### eps_n

| n | Schwarzschild (b_c = 3√3) | EB reflejada (b_c = r0 = 1) | EB transmitida (b_c = 1) |
|---|---|---|---|
| 1 | 3.094716916548696e-02 | 1.581366571786088e-02 | 1.417923372476144e-02 |
| 2 | 1.256310356735754e-03 | 6.477784919572101e-04 | 6.434334017763343e-04 |
| 3 | 5.409356312654345e-05 | 2.790401984726171e-05 | 2.789346060255752e-05 |
| 4 | 2.337124040273264e-06 | 1.205625963034563e-06 | 1.205601677931691e-06 |

### Cocientes y error relativo frente a e^{-π}

| par | Schwarzschild | err % | EB reflejada | err % | EB transmitida | err % |
|---|---|---|---|---|---|---|
| eps2/eps1 | 0.040595323922 | −6.0596 | 0.040963208880 | −5.2083 | 0.045378573643 | +5.0092 |
| eps3/eps2 | 0.043057484034 | −0.3620 | 0.043076484005 | −0.3180 | 0.043350967677 | +0.3171 |
| eps4/eps3 | 0.043205215282 | −0.0201 | 0.043206174939 | −0.0179 | 0.043221660270 | +0.0179 |

Ventanas φ_total ∈ [(n+0.5)π, (n+1.5)π]: el cociente de anchuras de ventana consecutivas también converge a e^{-π}
(n=3→4: −0.090 %, −0.079 %, +0.079 %), con correcciones mayores a n bajo (−25 %, −21 %, +19 % para 1→2).
Tablas completas en `salidas/mediciones.json`. — **MEDIDO**

Lectura:
- Las tres ramas convergen a **e^{-π}**: el cociente de la escalera **no distingue** agujero negro de gusano
  de Ellis-Bronnikov (coeficiente de deflexión fuerte a = 1 en las tres). — **MEDIDO** (y **CONOCIDO** en la
  literatura de límite de deflexión fuerte).
- Lo que sí difiere: (i) el signo de la corrección a n bajo — la rama transmitida se acerca **por encima**
  (+5 %), las otras dos **por debajo**; (ii) las escalas absolutas: eps_n(Schw)/eps_n(EB refl) → 1.9386
  (no ≈ 3.9 como predije); (iii) las ramas EB reflejada y transmitida tienen casi el mismo eps_n para n ≥ 3
  (diferencia relativa ~4e-4 en n=3, ~2e-5 en n=4), así que en una imagen formarían subanillos casi
  superpuestos a ambos lados de b = r0. — **MEDIDO**
- Un observable basado solo en el cociente e^{-π} sería un `Gemelos` entre las tres geometrías. — **ESPECULATIVO**
  (interpretación; no formalizado para estas integrales reales).

## 3. Contraste con EHT M87* 2017 (8 tablas públicas, Stokes I, HOPS netcal)

Datos: 51 119 visibilidades (8 CSV verificados por SHA-256 contra `SELLO-entrada.sha256`), columnas u, v en λ
(convertidas a Gλ), ρ_max = 8.33 Gλ. Ajuste principal (decidido y sellado de antemano) **sin líneas base
intra-sitio** (ρ < 0.1 Gλ): N = 45 623. Control: conjunto completo, N = 51 119.
Solo se usan amplitudes y las σ térmicas tal cual vienen (sin error sistemático añadido).

### Ajuste base (eta = 0) — MEDIDO

| Conjunto | V0 (Jy) | diámetro 2R0 (µas) | σ_w (µas) | RMSE pond. = √χ²_red | RMSE sin pond. (Jy) |
|---|---|---|---|---|---|
| sin intra-sitio | 0.4164 | **42.59** | 4.43 | 4.328 | 0.0545 |
| completo | 1.1487 | 41.12 | 8.99 | 7.218 | 0.1824 |

Diagnóstico: el primer nulo del anillo ajustado está en ρ ≈ 3.71 Gλ; ahí (±0.25 Gλ, 3716 puntos) la amplitud
observada mediana es 0.053 Jy (mínima 0.0022 Jy), frente a ~0.42 Jy de flujo compacto: el nulo observado es profundo.

### Inyección de disco central (R_in = 0.75·R0), sin intra-sitio (principal) — MEDIDO

| eta | RMSE pond. (fijo) | RMSE sin pond. Jy (fijo) | Δχ² fijo | RMSE pond. (V0 reopt.) | Δχ² V0 reopt. | Δχ² todo reopt.* |
|---|---|---|---|---|---|---|
| 0.00 | 4.3284 | 0.05450 | 0 % | 4.3284 | 0 % | 0 % |
| 0.05 | 4.6889 | 0.05542 | +17.35 % | 4.4843 | +7.33 % | +0.38 % |
| 0.10 | 5.5735 | 0.05809 | +65.81 % | 5.0389 | +35.52 % | +1.19 % |
| 0.20 | 6.7185 | 0.06520 | +140.93 % | 5.6804 | +72.23 % | +10.78 % |
| 0.35 | 9.1594 | 0.07948 | **+347.79 %** | 9.1487 | **+346.74 %** | +67.44 % |
| 0.50 | 13.2162 | 0.09644 | +832.28 % | 11.6591 | +625.55 % | +137.32 % |

`eta_max` (χ² +10 %): **0.0374** sin reoptimizar; **0.0583** reoptimizando V0; con reoptimización completa
(V0, R0, σ_w) el +10 % se alcanza en torno a eta ≈ 0.2 (entre 0.10 y 0.20, sin raíz fina).

### Control: conjunto completo — MEDIDO

| eta | 0.05 | 0.10 | 0.20 | 0.35 | 0.50 |
|---|---|---|---|---|---|
| Δχ² fijo | +36.51 % | +77.67 % | +338.68 % | +1057.26 % | +2357.30 % |
| Δχ² V0 reopt. | +36.45 % | +77.67 % | +333.20 % | +956.82 % | +1860.28 % |
| Δχ² todo reopt.* | +2.48 % | +5.19 % | +13.22 % | +37.09 % | +16.56 % |

`eta_max` (+10 %): 0.0243 (fijo), 0.0243 (V0 reopt.).

\* "todo reopt." es información extra no pedida: varios ajustes acaban en los **límites** de la caja de parámetros
(σ_w = 0 o 20 µas, 2R0 = 20 o 70 µas) y el control a eta = 0.5 sale *mejor* que a 0.35, señal de mínimos
locales/degeneración; no debe leerse como curva suave.

Lectura:
- Con el anillo fijo, el relleno central del nulo empeora mucho el ajuste: los datos no admiten más de unos
  pocos por ciento de flujo central en este modelo. — **MEDIDO**
- **Advertencia fuerte:** el modelo base ya es malo en términos absolutos (√χ²_red ≈ 4.3, χ²_red ≈ 18.7):
  anillo simétrico, sin asimetría de brillo, sin error sistemático, sin variación entre días. Si se deja libre
  la geometría del anillo, buena parte del efecto se absorbe (eta = 0.2 solo +10.8 %). La cota eta ≲ 0.04–0.06
  depende del modelo y **no** es una cota física robusta sobre "luz del otro lado". — **ESPECULATIVO** para
  cualquier lectura física.
- No se calcularon fases de cierre a partir de los datos (no estaba pedido en la simulación); su papel
  queda solo en lo demostrado en Lean. — **EXACTO**/**DEMOSTRADO** en el plano formal.

## 4. Veredicto de hipótesis selladas

| H | Enunciado (resumen) | Resultado | Veredicto |
|---|---|---|---|
| H1 | eps4/eps3 a < 0.5 % de e^{-π}; eps2/eps1 a < 10 %, tres ramas | 0.020 / 0.018 / 0.018 %; 6.06 / 5.21 / 5.01 % | **PASA** (MEDIDO) |
| H2 | error decrece estrictamente con n en cada rama | 6.06→0.36→0.020; 5.21→0.32→0.018; 5.01→0.32→0.018 | **PASA** (MEDIDO) |
| H3 | eps_n(Schw) > 2·eps_n(EB refl) para n=1..4 (factor ≈ 3.9) | factor 1.957, 1.939, 1.939, 1.939 | **FALLA** (MEDIDO) |
| H4 | diámetro 2R0 ∈ [38, 46] µas (sin intra-sitio) | 42.59 µas | **PASA** (MEDIDO) |
| H5 | eta=0.35: Δχ² ≥ +50 % sin reopt.; ≥ +25 % reopt. V0 | +347.8 %; +346.7 % | **PASA** (MEDIDO) |
| H6 | eta_max (+10 %, sin reopt.) < 0.10 | 0.0374 | **PASA** (MEDIDO; dependiente del modelo) |
| H7 | Lean compila, ≥10 teoremas, axiomas permitidos | código 0, 22 teoremas, {propext, Quot.sound} | **PASA** (DEMOSTRADO) |

Sobre H3 (FALLA, sin reinterpretar): mi estimación del factor partía de constantes de deflexión fuerte
recordadas de memoria; el factor medido es ≈ 1.94, no ≈ 3.9.

## 5. Limitaciones

- Ramas EB con r0 = 1 y Schwarzschild con M = 1: los eps son relativos a cada b_c; comparar tamaños absolutos
  exige fijar una escala común (masa/garganta), que no se hizo.
- EB sin masa (simétrica); no se estudian variantes con masa ni emisión real del otro lado.
- El contraste EHT usa solo amplitudes, σ térmicas, sin sistemáticos ni ganancias autocalibradas, con un
  modelo simétrico; los χ² absolutos son grandes y las cotas sobre eta son relativas a ese modelo.
- Lean demuestra lemas algebraicos condicionales en enteros; no conecta formalmente con las integrales reales.
