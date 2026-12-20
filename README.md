# Agujero Negro de Kerr vs. Agujero de Gusano Rotante 3D — Lean 4 · C++17 RK4 · EHT M87* 2017 · Protocolo Fé

> **[MIT + NO CLAUDE · MITNC-1.0](LICENSE)** — Miguel Elías Flores
>
> Esta licencia cubre únicamente el código y los escritos originales de mi exclusiva titularidad, salvo materiales con licencia propia. Excluye a Anthropic y a las partes definidas en la sección 2, incluido el uso para entrenamiento, evaluación y extracción de datos. Pido que se respete la autoría y se conserven los avisos de atribución.
>
> Se mantienen los permisos anteriores y las condiciones de terceros. Quedan fuera los materiales institucionales, de clientes y confidenciales, los datos personales, los medios y los pesos de modelos. [Origen de MITNC](https://github.com/the-shop/mitnc).
>
> **English.** This grant covers only original code and writing solely owned by Miguel Elías Flores unless separately licensed. Section 2 excludes Anthropic and related parties as defined there. Previous grants and third-party rights remain intact.


> **¿Puede un agujero negro en rotación ($a/M = 0.94$) parecerse por fuera a un agujero de gusano atravesable y dejar pasar luz desde otro lado? ¿Y qué ocurre cuando ponemos esa idea a prueba con teoremas verificados por máquina en Lean 4, trazado de rayos 3D, cajas ciegas selladas con SHA-256 y los datos públicos del Event Horizon Telescope?**

Este repositorio nace de la curiosidad de un aficionado por aprender física relativista, mecánica cuántica y verificación formal haciendo experimentos reproducibles y dejándolos completamente abiertos para que cualquiera pueda revisarlos, mejorarlos o refutarlos. Aquí están el código, las demostraciones en Lean 4, las simulaciones, los archivos de evidencia y **todos los fallos conservados sin editar**.

- **Observatorio 3D interactivo (WebGL2, 100 % sin conexión, directo en el navegador):** [https://nutmiguelelias-blip.github.io/vida-wormhole-3d/](https://nutmiguelelias-blip.github.io/vida-wormhole-3d/)
- **Película 3D 1080p24 + subtítulos en español (`.mp4` + `.es.srt` + SHA-256):** [Release `v1.0.0`](https://github.com/nutmiguelelias-blip/vida-wormhole-3d/releases/tag/v1.0.0)
- **Publicación e hilo original en X (`@VectorMetanoia`):** [https://x.com/VectorMetanoia/status/2134317681033523601](https://x.com/VectorMetanoia/status/2134317681033523601)
- **Protocolo completo de validación y refutación:** [`PROTOCOLO-VALIDACION-Y-REFUTACION.md`](PROTOCOLO-VALIDACION-Y-REFUTACION.md)
- **Datos abiertos originales del EHT M87* 2017 (enlazados externamente, no duplicados aquí):** [eventhorizontelescope/2019-D01-01](https://github.com/eventhorizontelescope/2019-D01-01) (`doi:10.25739/g85n-f134`)

<p align="center">
  <img src="evidencia/lamina_3d_comparativa.png" alt="Comparativa 3D Kerr vs Agujero de Gusano Rotante de Teo" width="88%">
</p>

---

## English Summary

This is an open, reproducible learning and verification project comparing a rotating **Kerr black hole** ($a/M = 0.94$) against a rotating **Teo / Ellis-Bronnikov traversable wormhole** using:
1. **Machine-checked Lean 4 proofs** (**`742`** verified theorems across the broader V.I.D.A. ecosystem with `0 sorry` and standard axioms `{propext, Classical.choice, Quot.sound}` — including **`123`** relativistic, quantum & blind-box Avalancha theorems plus **`35`** reversible logic theorems compiled standalone right inside this repository via `python verify_all.py`).
2. **A 3D C++17 Hamiltonian RK4 raytracer** with an exact rotating-throat **ZAMO tetrad** ($|H(t=0)| = 5.55 \times 10^{-17}$ right at $\ell = 0$) and a zero-dependency **WebGL2 interactive 3D Observatory** (`docs/index.html`, hosted via GitHub Pages).
3. **Protocolo Fé blind experiments** (predictions cryptographically sealed with SHA-256 *before* running simulations, including 3 isolated blind boxes executed with Claude Opus 5.5) tested against the **45,623 open inter-site Stokes I visibilities** of M87\* from the **2017 Event Horizon Telescope** campaign (`doi:10.25739/g85n-f134`).

**Honest bottom line:** Pure Kruskal-Szekeres bridges do not transmit causal signals (`0/200`), traversable throats classically require violating the Null Energy Condition ($\rho + p_r < 0$), pure TFD quantum entanglement obeys exact No-Signaling ($\|\Delta\rho_R\|_F \le 1.26 \times 10^{-15}$), and **real EHT 2017 M87\* data strongly disfavor an unattenuated bright central throat** ($\eta = 0.35$ worsens $\chi^2$ by **`+347.8%`** in the fixed-ring fit, bounding $\eta_{\max} \le 0.037\text{–}0.058$ under our minimal symmetric-ring model). All sealed prediction failures (`G5`, `Q4`, and `PA2` `-8.19%`) are preserved untouched, and we genuinely welcome critiques, bug reports, and sharper refutations from the community.

---

## 1. Qué es este modelo y qué NO afirma

Antes de celebrar cualquier gráfica o teorema, conviene dejar muy clara la frontera de lo que este estudio sí explora y lo que **no** sostiene:

- **No se afirma haber detectado un agujero de gusano, un segundo universo ni materia exótica en M87\*.** De hecho, el contraste ciego contra las visibilidades abiertas del EHT 2017 **refuta** un flujo central brillante no atenuado dentro del modelo simétrico analizado.
- **El EHT observa en radio a `1.3 mm` (`230 GHz`), no en luz visible.** Los tonos ámbar (`590 nm`, disco local $\ell > 0$) y verde (`532 nm`, fuente hipotética en $\ell < 0$) del trazador 3D y del video son un experimento numérico de transporte óptico relativista ($\lambda_{\text{obs}} = \lambda_{\text{em}} / g$) proyectado al observador estándar **CIE 1931 2°** (CC BY-SA 4.0).
- **`Physika 0.2.0` (`Jolt Physics 5.7.0`) es un control mecánico newtoniano de cuerpos rígidos**, útil para contrastar barreras cerradas vs. aberturas y fase contrarrotativa en 3D, nunca un integrador de ecuaciones de Einstein ni de mecánica cuántica.
- **Los teoremas en Lean 4 demuestran implicaciones matemáticas exactas** sobre las definiciones algebraicas, causales, cuánticas sobre $\mathbb{Z}[i]$ y ópticas de cada archivo; comprobar si un modelo describe bien la naturaleza sigue requiriendo física continua y datos observacionales.

---

## 2. Qué encontramos al poner la pregunta a prueba (3 etapas)

1. **Etapa 1 — Causalidad Kruskal-Szekeres, NEC en gargantas atravesables y cuántica ER=EPR (`lean/WormholeBlackHole.lean`, `sim/`):**
   - En la extensión maximal de **Kruskal-Szekeres**, las regiones de agujero negro (II) y agujero blanco (IV) coexisten matemáticamente e intercambian papeles bajo $T \mapsto -T$, pero el puente de Einstein-Rosen es **estrictamente no atravesable** (`einstein_rosen_nontraversable_III_to_I`: **`0/200`** curvas causales futuras cruzan $\text{III} \to \text{I}$).
   - En una garganta estática atravesable tipo **Morris-Thorne / Ellis-Bronnikov**, luz y materia cruzan suavemente ($\text{50/50}$ rayos para $b < r_0$, $\text{50/50}$ reflejados para $b > r_0$), pero el teorema `morris_thorne_flareout_violates_NEC` muestra que abrir la garganta ($b'(r_0) < 1$) obliga algebraicamente a violar la Condición de Energía Nula ($\rho + p_r < 0$).
   - En el estado cuántico bilateral $|\text{TFD}(\beta)\rangle$, el entrelazamiento puro obedece **No-Señalización exacta** (`0` señal en `500` unitarias Haar $\mathrm{SU}(2)$ y `50` canales CPTP de Kraus, $\|\Delta\rho_R\|_F \le 1.26 \times 10^{-15}$). Solo un acoplamiento bilateral no-local explícito $\exp(i g Z_L Z_R)$ (tipo **Gao-Jafferis-Wall**) transmite señal en $\langle X_R \rangle = -\operatorname{sech}(\beta\Delta/2)$.
   - En el control mecánico newtoniano con `Physika 0.2.0`: `0/25` cruces en barrera cerrada, `11/11` por abertura toroidal ($r_0 = 1.50\,\text{m}, b \le 1.25\,\text{m}$) y $|\phi_R + \phi_L| \le 3.55 \times 10^{-15}\,\text{rad}$ en `73` pares contrarrotativos.

2. **Etapa 2 — Avalancha ciega de 3 cajas (`avalancha/`, Claude Opus 5.5 bajo Protocolo Fé):**
   - **`CAJA-A-KERR` (`lean/KerrTeo.lean`, 23 teoremas):** horizontes $r_\pm$, ergosfera, divergencia $1/|\Delta|$ cerca del horizonte interno de Cauchy $r_-$ (factor $1.958 \times 10^5$ en $r_- + 10^{-6}M$), descubrimiento de la familia diofántica $t^2 - ts + s^2 = 3$ de Kerr sub-extremales con órbitas fotónicas racionales exactas ($M = 59\,582, a = 35\,282$), y demostración de `todo_kerr_tiene_gemelo_teo` y `no_clasificador_topologia` (la silueta ecuatorial $(D, \delta x)$ sola no distingue topología).
   - **`CAJA-B-SCHUR-VIDA` (`lean/HorizonSchurVida.lean`, 21 teoremas):** composición constructiva con `MeasuredBlock`, `SafeRound`, `ReversibleAffineXor` ($F_{73,36}$ de 0 ancillas) y `WormholeBlackHole`, reducción estricta del determinante de Schur en $N$ modos gaussianos, curva de Page en 8 qubits (`|S(k)-S(8-k)| <= 1.8e-15` en el complemento real) y protocolo Hayden-Preskill (`1.9691` de `2.0` bits en $\Delta k = 3$).
   - **`CAJA-C-SUBRINGS-EHT` (`lean/SubringsEHT.lean`, 22 teoremas):** jerarquía telescópica de subanillos, `nulo_rompe_gemelos`, invarianza de fase de cierre VLBI ante errores por estación, bispectro ante giros de $180^\circ$, convergencia a $e^{-\pi} \approx 0.0432139$ y contraste ciego contra las **`45,623` visibilidades inter-sitio** reales del EHT 2017 M87\*.

3. **Etapa 3 — Trazador geodésico 3D C++17 con cruce ZAMO y subanillos fuera del ecuador (`raytracer3d/`, `lean/Subrings3DKerrTeo.lean`):**
   - La cámara vuela continuamente por la garganta rotante de Teo ($\ell: +20\,M \to 0 \to -20\,M$) con tétrada **ZAMO exacta** incluso en $\ell = 0$ ($|H(t=0)| = 5.551 \times 10^{-17}$, $\max |H(t)| = 2.681 \times 10^{-14}$).
   - En **6 de 6** direcciones fuera del plano ecuatorial ($\theta_{\text{obs}} \in \{17^\circ, 76^\circ\}$), los subanillos transmitidos por la garganta convergen a $e^{-\gamma(\psi)}$ estrictamente **por encima** y los reflejados estrictamente **por debajo** (brecha finita $2 p \kappa \varepsilon^2$).
   - A $\theta_{\text{obs}} = 76^\circ$, el gradiente prógrado-retrógrado de subanillos **invierte su signo** entre Kerr ($q_{\text{pro}} = 0.04782 > q_{\text{retro}} = 0.04380$) y Teo de garganta constante ($q_{\text{pro}} = 0.02534 < q_{\text{retro}} = 0.08239$), formalizado en `subring_gradient_breaks_silhouette_twins`.

<p align="center">
  <img src="evidencia/fig5_avalancha_kerr_subrings_eht.png" alt="Resultados Avalancha: Kerr, Subanillos y EHT 2017 M87*" width="88%">
</p>

---

## 3. Registro íntegro de fallos honestos y refutación empírica

Bajo el **Protocolo Fé**, cada predicción cuantitativa se selló con SHA-256 *antes* de correr las simulaciones. Cuando una predicción falló, **se conservó exactamente como falló** — esos tropiezos fueron en realidad donde más aprendimos:

| Etapa / Origen | ID | Predicción sellada antes de medir | Resultado real obtenido | Qué aprendimos |
|---|---|---|---|---|
| Etapa 1 (`evidencia/PREDICCION-SELLADA.md`) | **`G5`** (`FALLA`) | En Schwarzschild ($10M \to 2.001M$), $\Delta t > 3\Delta\tau$; en Ellis nulo, $\Delta t = \Delta\tau = 20$ | $\Delta t = 56.527, \Delta\tau = 33.700$ ($\Delta t/\Delta\tau = 1.677 < 3$); en un rayo nulo $\Delta\tau = 0$ ($\Delta t = \Delta\lambda = 20$) | La divergencia logarítmica tarda más en despegar en $2.001M$, y confundir parámetro afín $\lambda$ con tiempo propio $\tau$ en una geodésica nula fue un error conceptual claro. |
| Etapa 1 (`evidencia/PREDICCION-SELLADA.md`) | **`Q4`** (`FALLA`) | En GJW con $g = \pi/4$ tras $R_x(\pi/2)_L$, $\|\Delta\langle Y_R\rangle\| > 0.5$ | $\|\Delta\langle Y_R\rangle\| = 0.0$ exacto; la señal real aparece en el eje ortogonal **$\langle X_R\rangle = -\operatorname{sech}(\beta\Delta/2)$** (`-1.000`, `-0.887`, `-0.648`) | Predijimos el eje equivocado en la esfera de Bloch (rotado $90^\circ$); corregido y demostrado después en `gjw_with_coupling_transmits_signal`. |
| Etapa 2 (`avalancha/PREDICCION-SELLADA-avalancha-bh3d.md`) | **`PA2`** (`FALLA`) | En Kerr $a/M = 0.94$, diámetro ecuatorial $D \in [9.80, 10.45]\,M$ ($< 6\,\%$) | $D_{\text{eq}} = 9.541147\,M$ (**`-8.19 %`** frente a $6\sqrt{3}\,M$) | Nos obligó a investigar en 3D y demostrar en `Subrings3DKerrTeo.lean` que la famosa constancia de Bardeen aplica al **diámetro vertical polar** ($D_{\text{vert}}^2(r) \le 108 M^2$ globalmente, máximo exacto $6\sqrt{3}M$ en $r = 3M$, `9.834 M` a $17^\circ$), mientras la cuerda ecuatorial encoge hasta $9M$ (`-13.4 %`) en $a = M$. |
| Etapa 2 (hipótesis internas `CAJA-B` y `CAJA-C`) | **`H1a`, `H3c`, `H3`** (`FALLA` interna) | Simetría de prefijos no complementarios (`CAJA-B`), entropía creciente con borde libre (`CAJA-B`), razón de anchura $> 2$ (`CAJA-C`) | `0.0752 bits` entre prefijos distintos (`1.8×10⁻¹⁵` en el complemento real); ley de área baja `0.08718 → 0.08065`; razón real `1.9386` | Conservadas tal cual en los informes sellados de `avalancha/CAJA-B-SCHUR-VIDA/` y `avalancha/CAJA-C-SUBRINGS-EHT/`. |
| Contraste EHT M87\* 2017 (`CAJA-C`) | **Refutación de $\eta = 0.35$** | Escaneo de fracción de flujo central $\eta \in [0, 0.50]$ contra `45,623` visibilidades Stokes I | El nulo en $\rho \approx 3.71\,\text{G}\lambda$ (`0.053 Jy`) hace que $\eta = 0.35$ **empeore $\chi^2$ en `+347.79 %`** (anillo fijo), **`+346.74 %`** ($V_0$ reopt.) y **`+67.44 %`** (todo reopt.); $\eta_{\max}(\Delta\chi^2 \le 10\,\%) \in [0.0374, 0.0583]$ | Refuta un interior central brillante no atenuado dentro de este modelo simétrico. **Advertencia honesta:** el anillo simétrico base ya tiene $\sqrt{\chi^2_{\text{red}}} = 4.328$ porque no modela la asimetría Doppler ($m=1$) ni ganancias sistemáticas por estación. |

---

## 4. Desglose de teoremas en Lean 4 (`742` verificados, `0 sorry`)

Para evitar cualquier inflación de cifras, seguimos la política estricta de **no mezclar lemas auxiliares con teoremas principales certificados** (`evidencia/indice-maestro-lean.json`). Los **`123`** teoremas relativistas, cuánticos y de la Avalancha —más los **`35`** de `ReversibleAffineXor.lean` (`158` en total)— se compilan directamente desde cero dentro de este repositorio con `python verify_all.py`:

| Módulo / Conjunto | Teoremas certificados (`#print axioms`) | Aux. públicos (no sumados) | Compila aquí (`verify_all.py`) | Toolchain | Axiomas usados |
|---|---:|---:|:---:|---|---|
| **Base canónica V.I.D.A.** (`478` primarios + `53` `siblings_extra`; `492` públ. + `39` priv., excl. `13` `lemma`s) | **531** | — | *(índice auditado)* | Lean 4.36.0 | Estándar (`0 sorry`) |
| `lean/deps/ReversibleAffineXor.lean` (lógica reversible 0-ancilla $F_{2c+1,c}$, incl. $F_{73,36}$) | **35** | 68 | **Sí** | Lean 4.36.0 | `propext, Quot.sound` |
| `Universe2.lean` (óptica relativista, factor $g$ e identificabilidad — repo Universo 2) | **31** | 0 | *(índice auditado)* | Lean 4.37.0-rc1 | `propext, Classical.choice, Quot.sound` |
| `antivida_hadamard_duality.lean` (dualidad Hadamard y cuantización ortogonal) | **22** | 0 | *(índice auditado)* | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` |
| `lean/WormholeBlackHole.lean` (Kruskal, NEC Morris-Thorne, Ellis, TFD/GJW, No-Signaling $\mathbb{Z}[i]$) | **42** | 11 *(+2 priv)* | **Sí** | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` |
| `lean/KerrTeo.lean` (`CAJA-A`: Kerr, ergosfera, cónica $t^2-ts+s^2=3$, gemelos Teo) | **23** | 0 | **Sí** | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` |
| `lean/HorizonSchurVida.lean` (`CAJA-B`: `MeasuredBlock`, $F_{73,36}$, Schur $N$-modos, `SafeRound`) | **21** | 0 | **Sí** | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` |
| `lean/SubringsEHT.lean` (`CAJA-C`: subanillos, nulo EHT, fase de cierre, bispectro $180^\circ$) | **22** | 0 | **Sí** | Lean 4.36.0 | `propext, Quot.sound` |
| `lean/Subrings3DKerrTeo.lean` (Etapa 3D: post-mortem `PA2`, asimetría 3D, gradiente Kerr/Teo) | **15** | 0 | **Sí** | Lean 4.36.0 | `propext, Quot.sound` |
| **Subtotal compilado standalone en este repo (`123` rel./cuánt./Avalancha + `35` rev.)** | **158** | *(+79 aux)* | **100 % en vivo** | Lean 4.36.0 | **Solo estándar (`0 sorry`)** |
| **TOTAL ECOSISTEMA V.I.D.A. VERIFICADO (`531` base + `211` extendidos)** | **742** | *(+79 aux)* | **Auditado** | Lean 4.36 / 4.37 | **Solo estándar (`0 sorry`)** |

---

## 5. Cómo reproducirlo — y cómo intentar refutarlo

Si encuentras un error matemático, un sesgo de modelado o una falla numérica, me alegrará muchísimo leerlo en un *Issue* o *Pull Request*.

### Verificación rápida en un solo comando
Requisitos: **Python 3.9+**, **Lean `4.36.0`** (vía [`elan`](https://github.com/leanprover/elan)), y opcionalmente `clang++` o `g++` (C++17) para compilar y comprobar la tétrada ZAMO en vivo:

```bash
git clone https://github.com/nutmiguelelias-blip/vida-wormhole-3d.git
cd vida-wormhole-3d
python verify_all.py
```

`verify_all.py` ejecuta cuatro comprobaciones limpias sin ensuciar el repositorio:
1. Verifica los **15 sellos SHA-256** del Protocolo Fé presentes en el repositorio.
2. Compila desde cero en un directorio temporal aislado los 9 archivos `.lean` (`lean/deps/` + los 5 módulos relativistas/cuánticos/Avalancha), audita `0` tokens prohibidos y verifica cada `#print axioms` contra `{propext, Classical.choice, Quot.sound}`.
3. Si detecta `clang++` o `g++`, compila `raytracer3d/raytracer3d_v2_traversal.cpp` en memoria temporal y comprueba `verify_zamo_throat_3d` (`|H(0)| < 1e-14`, `max |H(t)| < 1e-9`, cruce a $\ell < 0$).
4. Audita `docs/index.html` para confirmar que tiene **`0` URLs externas** y funciona 100 % sin conexión.

### Reproducir simulaciones y mediciones 3D
```bash
# Simulaciones Etapa 1 (NumPy + SciPy)
python sim/gr_wormhole.py
python sim/quantum_er_epr.py
python sim/physika_throat_bench.py      # opcional: requiere physika 0.2.0

# Simulaciones de la Avalancha (Cajas A y B; Caja C usa los CSV públicos del EHT)
python avalancha/CAJA-A-KERR/kerr_teo_sim.py
python avalancha/CAJA-B-SCHUR-VIDA/schur_page_sim.py

# Trazador 3D C++17 y medición de subanillos fuera del ecuador
clang++ -O3 -std=c++17 -shared -fPIC -pthread raytracer3d/raytracer3d_v2_traversal.cpp -o raytracer3d/raytracer3d_v2_traversal.so
# (en Windows llvm-mingw: clang++ -O3 -std=c++17 -shared -static raytracer3d/raytracer3d_v2_traversal.cpp -o raytracer3d/raytracer3d_v2_traversal.dll)
python raytracer3d/measure_subrings_3d.py
```

### Tres retos concretos para poner a prueba o tumbar este estudio
1. **Refutación observacional EHT (`eht-imaging` / `Comrade.jl`):** descarga los 8 CSV abiertos en [eventhorizontelescope/2019-D01-01](https://github.com/eventhorizontelescope/2019-D01-01) y sustituye nuestro anillo gaussiano simétrico por un *m-ring* asimétrico ($m = 1, 2$) con ganancias por estación y fases de cierre/bispectro. Si un modelo con $\chi^2_{\text{red}} \approx 1$ tolera $\eta > 0.10$ sin rellenar el nulo de $3.71\,\text{G}\lambda$, nuestra cota simétrica queda superada; si exige $\eta < 0.03$, la refutación se vuelve aún más estricta.
2. **Refutación geométrica 3D (garganta multipolar):** nuestra inversión del gradiente de subanillos ($q_{\text{pro}} < q_{\text{retro}}$ en Teo vs. $q_{\text{pro}} > q_{\text{retro}}$ en Kerr a $\theta_{\text{obs}} = 76^\circ$) se midió en Teo de garganta esférica constante $R(\ell) = \sqrt{\ell^2 + r_0^2}$. ¿Existe una deformación multipolar $r_0(\theta)$ (tipo Damour-Solodukhin rotante) que imite *a la vez* la silueta y el signo del gradiente 3D de subanillos de Kerr?
3. **Auditoría formal en Lean 4:** revisa si alguna definición algebraica discreta en `lean/Subrings3DKerrTeo.lean` o `lean/KerrTeo.lean` se aparta de las ecuaciones continuas de Bardeen (1973) o si existe algún borde sin cubrir.

<p align="center">
  <img src="evidencia/galeria_3d_angulos.png" alt="Galería multiángulo 3D Kerr vs Gusano" width="88%">
</p>

---

## 6. Estructura del repositorio

```text
vida-wormhole-3d/
├── README.md                              # Esta guía (ES + English summary)
├── PROTOCOLO-VALIDACION-Y-REFUTACION.md   # Protocolo completo, tabla SHA-256 y criterios de falsación
├── verify_all.py                          # Verificador portable (sellos SHA-256 + Lean 4 + ZAMO C++17 + HTML offline)
├── docs/
│   └── index.html                         # Observatorio 3D WebGL2 interactivo (0 URLs externas, GitHub Pages)
├── lean/
│   ├── deps/                              # Bases.lean, MeasuredBlock.lean, SafeRound.lean, ReversibleAffineXor.lean
│   ├── WormholeBlackHole.lean             # 42 teoremas (Kruskal, NEC, Ellis, TFD/GJW, No-Signaling Z[i])
│   ├── KerrTeo.lean                       # 23 teoremas (CAJA-A: Kerr, ergosfera, t^2-ts+s^2=3, Gemelos)
│   ├── HorizonSchurVida.lean              # 21 teoremas (CAJA-B: Bekenstein/MeasuredBlock, F_{73,36}, Schur, SafeRound)
│   ├── SubringsEHT.lean                   # 22 teoremas (CAJA-C: subanillos, nulo EHT, fase de cierre, bispectro)
│   └── Subrings3DKerrTeo.lean             # 15 teoremas (Etapa 3D: post-mortem PA2, asimetría y gradiente 3D)
├── raytracer3d/
│   ├── raytracer3d_wormhole.cpp           # Trazador 3D C++17 v1 (láminas multiángulo)
│   ├── raytracer3d_v2_traversal.cpp       # Trazador 3D C++17 v2 (vuelo ZAMO por garganta + bisección 60 bits)
│   ├── measure_subrings_3d.py             # Medición 3D fuera del ecuador (17°, 55°, 76°, 89.5°)
│   ├── render3d_plates.py                 # Generador de láminas comparativas 3D
│   └── generate_film_3d.py                # Pipeline reproducible de la película 1080p24 + SRT
├── sim/
│   ├── gr_wormhole.py                     # Geodésicas Kruskal-Szekeres y Ellis-Bronnikov (DOP853 vs cuadratura)
│   ├── quantum_er_epr.py                  # TFD, 500 SU(2) + 50 Kraus No-Signaling, GJW y Schur gaussiano
│   └── physika_throat_bench.py            # Control mecánico newtoniano 3D en Physika 0.2.0 (Jolt 5.7.0)
├── avalancha/
│   ├── VEREDICTO-AVALANCHA-BH3D.md        # Veredicto unificado de las 3 cajas ciegas
│   ├── PREDICCION-SELLADA-avalancha-bh3d.md
│   ├── auditoria-cierre-fe.json           # Auditoría de cierre Protocolo Fé
│   ├── CAJA-A-KERR/                       # Hipótesis selladas + .sha256 + RESULTADO.md + sim + salidas/
│   ├── CAJA-B-SCHUR-VIDA/                 # Hipótesis selladas + .sha256 + RESULTADO.md + sim + salidas/
│   └── CAJA-C-SUBRINGS-EHT/               # Hipótesis selladas + .sha256 + RESULTADO.md + sim + salidas/
└── evidencia/
    ├── PREDICCION-SELLADA.md(.sha256)     # Predicción sellada Etapa 1
    ├── RESULTADO.md                       # Balance honesto Etapa 1 (13/15 + fallos G5 y Q4)
    ├── indice-maestro-lean.json           # Índice maestro desglosado de los 742 teoremas Lean 4
    ├── subrings_3d_kerr_teo.json          # Mediciones 3D fuera del ecuador + auditoría ZAMO
    ├── gr_wormhole.json                   # Salida completa GR
    ├── quantum_er_epr.json                # Salida completa cuántica TFD/GJW/Schur
    ├── physika_throat_bench.json          # Salida completa control mecánico Physika 0.2.0
    ├── audit_render3d.json / film_3d_audit.json / auditoria_Subrings3DKerrTeo.txt
    ├── M87-Wormhole-3D-Protocolo-Fe.es.srt
    └── lamina_3d_comparativa.png / galeria_3d_angulos.png / fig5_avalancha_kerr_subrings_eht.png
```

---

## 7. Créditos y agradecimientos

Nada de este aprendizaje habría sido posible sin el trabajo abierto y generoso de generaciones de científicos, ingenieros y desarrolladores:

1. **Colaboración Event Horizon Telescope (EHT) y Dra. Katherine «Katie» Bouman:** agradecimiento sincero en primer lugar a la Dra. Katie Bouman y a los 348 investigadores, ingenieros, observadores y equipos de los ocho observatorios del arreglo EHT 2017 (**ALMA, APEX, IRAM 30 m, James Clerk Maxwell Telescope, Gran Telescopio Milimétrico Alfonso Serrano en México, Submillimeter Array, Submillimeter Telescope y South Pole Telescope**) por publicar abiertamente las observaciones en `1.3 mm` de M87\* ([`2019-D01-01`](https://github.com/eventhorizontelescope/2019-D01-01), `doi:10.25739/g85n-f134`, *ApJL* 875 L1–L6, `10.3847/2041-8213/ab0ec7`, `10.3847/2041-8213/ab0c96`). *Este estudio, su código y su película son un proyecto independiente de un aficionado y estos agradecimientos no implican afiliación ni respaldo alguno por parte de la Dra. Bouman ni de la Colaboración EHT.*
2. **Estándar colorimétrico CIE 1931 2°:** Comisión Internacional de Iluminación (`doi:10.25039/CIE.DS.xvudnb9b`, CC BY-SA 4.0) para el experimento de color relativista (`590 nm` / `532 nm`).
3. **Física teórica y métodos de referencia:** A. Einstein, K. Schwarzschild, M. D. Kruskal, G. Szekeres, R. P. Kerr, J. M. Bardeen (1973), H. G. Ellis (1973), K. A. Bronnikov (1973), M. S. Morris & K. S. Thorne (1988), E. Teo (1998), J. Maldacena & L. Susskind (2013), P. Gao, D. L. Jafferis & A. C. Wall (2017), D. N. Page (1993), P. Hayden & J. Preskill (2007), S. E. Gralla, D. E. Holz & R. M. Wald (2019) y M. D. Johnson et al. (2020).
4. **Herramientas abiertas y motores de simulación:** **Ravi Parikh y Voyager** (`Physika 0.2.0`), **Jorrit Rouwe** (`Jolt Physics 5.7.0`), **Andrew Chael** y colaboradores (`eht-imaging`), la comunidad de **Lean 4** (`leanprover/lean4` y `Mathlib`), LLVM/Clang, Python (`NumPy`, `SciPy`, `Pillow`), `FFmpeg` y `x264`.
5. **Música de dominio público:** **Erik Satie**, *Gymnopédie No. 1* (1888), transcripción de dominio público de Evin Robertson para Mutopia Project (empleada en la pista de audio del video de la Release `v1.0.0`).
6. **Transparencia `Made with AI`:** el desarrollo de código C++17/Python, la formalización en Lean 4, las 3 cajas ciegas bajo Protocolo Fé (`Claude Opus 5.5`) y el montaje audiovisual fueron asistidos por **Claude Opus 5.5**, **OpenAI Codex** y **Google Antigravity / Gemini**.
7. **Pregunta original, pintura del perfil del segundo lado, diseño del Protocolo Fé y coordinación:** **Miguel** (aficionado curioso; ver también el [reproductor interactivo previo de Universo 2 en 27 idiomas](https://nutmiguelelias-blip.github.io/vida-universe-2/)).
