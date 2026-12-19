# Protocolo Abierto de Validación y Refutación — Agujero Negro de Kerr vs. Agujero de Gusano Rotante 3D (Lean 4 · C++17 RK4 · EHT 2017 M87* · Protocolo Fé)

**Fecha:** 2026-12-19  
**Perfil de divulgación en X:** `@VectorMetanoia` ([publicación original](https://x.com/VectorMetanoia/status/2134317681033523601))  
**Repositorio abierto reproducible:** `https://github.com/nutmiguelelias-blip/vida-wormhole-3d` (verificación rápida: `python verify_all.py`)  
**Rutas en este repositorio:** `lean/` + `lean/deps/`, `raytracer3d/`, `sim/`, `avalancha/`, `evidencia/`, `docs/index.html`  
*(Referencia histórica de custodia local original: Etapa 1 + 3D en `agujero-negro-wormhole-lean-20261219/`, Etapa 2 Avalancha Ciega en `avalancha-bh-wormhole-20261219/`)*  
**Verificador formal:** `Lean 4.36.0` (núcleo puro sin Mathlib) + `Lean 4.37.0-rc1` (`Universe2.lean` con Mathlib) — **`742` teoremas verificados (`0 sorry`, `0` axiomas propios)**

---

## 1. Qué es este modelo y qué NO afirma (frontera epistémica estricta)

Este paquete documenta una investigación computacional y formal abierta para responder con pruebas verificables por máquina y datos públicos a tres preguntas físicas concretas:

1. **¿Puede un agujero negro transmitir luz o materia desde «otro universo» y ser a la vez agujero negro y agujero blanco?**
   - En la extensión maximal de **Kruskal-Szekeres** (Schwarzschild eterno), la geometría contiene matemáticamente cuatro regiones: nuestro exterior (**I**), agujero negro futuro (**II**), segundo exterior asintótico (**III**) y agujero blanco pasado (**IV**), donde la inversión temporal $T \mapsto -T$ intercambia exactamente $\text{II} \leftrightarrow \text{IV}$. Sin embargo, el puente de Einstein-Rosen es **estrictamente no atravesable** ($\text{III} \to \text{I}$ prohibido para toda curva causal futura, $\Delta U \ge 0, \Delta V \ge 0$). Además, un agujero negro astrofísico formado por colapso gravitatorio cubre las regiones III y IV.
   - Para que luz o materia crucen suavemente de $\ell < 0$ a $\ell > 0$ se requiere una **garganta atravesable** (tipo **Morris-Thorne / Ellis-Bronnikov / Teo rotante**). En Relatividad General clásica, la condición geométrica de apertura (*flare-out* $b'(r_0) < 1$ en $b(r_0)=r_0$) obliga algebraicamente a violar la **Condición de Energía Nula** ($\rho + p_r < 0$, materia exótica).
   - En mecánica cuántica bilateral (**estado termofield double $|\text{TFD}(\beta)\rangle$ / ER=EPR**), el entrelazamiento puro entre dos lados **tampoco transmite señal** ante ninguna operación unitaria ni canal CPTP local en $L$ (*No-Signaling* exacto); solo un acoplamiento bilateral no-local explícito $\exp(i g Z_L Z_R)$ (protocolo tipo **Gao-Jafferis-Wall**) abre un canal correlacionado en $\langle X_R \rangle = -\operatorname{sech}(\beta\Delta/2)$.

2. **Si un agujero negro de Kerr en rotación ($a/M = 0.94$) y un agujero de gusano rotante de Teo tienen la misma silueta exterior $(D, \delta x)$, ¿cómo se distinguen en 3D?**
   - La silueta ecuatorial de dos parámetros $(D, \delta x)$ produce una colisión exacta de **`Gemelos` topológicos**: para todo Kerr sub-extremal existe un Teo calibrado con idéntico ancho y desplazamiento de centroide, haciendo imposible recuperar la topología solo desde $(D, \delta x)$.
   - Dos observables físicos **rompen esa degeneración**:
     1. **El interior de la sombra (relleno del nulo interferométrico):** en Kerr la región $b < b_c$ está causalmente atrapada ($0\,\%$ de transmisión desde otro exterior), mientras que en el gusano atravesable transmite el $100\,\%$ de los rayos con impacto interior ($\ell < 0 \to \ell > 0$).
     2. **La estructura fina 3D de subanillos fuera del plano ecuatorial:** medida con trazado geodésico 3D RK4 y formalizada en `Subrings3DKerrTeo.lean`, los rayos transmitidos por la garganta se aproximan al factor de Lyapunov $e^{-\gamma}$ **estrictamente por encima** y los reflejados **estrictamente por debajo** (brecha $2 p \kappa \varepsilon^2$ a orden finito), y el **gradiente prógrado-retrógrado 3D** ($q_{\text{pro}} - q_{\text{retro}}$) invierte su signo entre Kerr ($q_{\text{pro}} > q_{\text{retro}}$) y Teo de garganta constante ($q_{\text{pro}} < q_{\text{retro}}$).

3. **¿Qué dicen los datos reales abiertos de `1.3 mm` del Event Horizon Telescope (M87* 2017)?**
   - Contrastado a ciegas en `CAJA-C-SUBRINGS-EHT` contra las **`45,623` visibilidades inter-sitio** públicas de Stokes I (`HOPS netcal`, 8 tablas CSV de abril de 2017, `doi:10.25739/g85n-f134`), M87* presenta un **nulo interferométrico profundo** en $\rho \approx 3.71\,\text{G}\lambda$ (mediana $0.053\,\text{Jy}$ frente a $V_0 \approx 0.416\,\text{Jy}$, diámetro $2R_0 = 42.59\,\mu\text{as}$).
   - **Refutación empírica del flujo central brillante:** inyectar una fracción $\eta = 0.35$ de flujo central no atenuado dentro de la sombra ($R_{\text{in}} = 0.75 R_0$) rellena ese nulo y **degrada el $\chi^2$ en `+347.79 %`** (anillo fijo), **`+346.74 %`** ($V_0$ reoptimizado) y **`+67.44 %`** (reoptimizando $V_0, R_0, \sigma_w$). Dentro del modelo de anillo simétrico, exigir $\Delta\chi^2 \le +10\,\%$ acota la fracción central a **$\eta_{\max} \in [0.0374, 0.0583]$** ($\lesssim 3.7\text{–}5.8\,\%$).

> **Declaración explícita de alcance:**
> - **No se afirma** la detección astrofísica de un agujero de gusano, de un segundo universo ni de materia exótica en M87*.
> - Las observaciones del EHT son interferometría de **radio a `1.3 mm` (`230 GHz`)**. Las longitudes de onda de `590 nm` (ámbar, disco local $\ell > 0$) y `532 nm` (verde, fuente hipotética del otro lado $\ell < 0$) en el trazador 3D y en el video son un **experimento numérico de transporte óptico relativista** mapeado al observador estándar **CIE 1931 2°** (CC BY-SA 4.0).
> - El banco `Physika 0.2.0` (`Jolt Physics 5.7.0`) es un **control mecánico newtoniano de cuerpos rígidos** (colisión en barrera vs. abertura toroidal y conservación de fase contrarrotativa), nunca un integrador de ecuaciones de Einstein.
> - Los teoremas de Lean 4 demuestran implicaciones matemáticas exactas (sin errores de redondeo ni axiomas ad hoc) sobre las estructuras algebraicas, causales, cuánticas sobre $\mathbb{Z}[i]$ y ópticas discretas/escaladas definidas en cada módulo.

---

## 2. Arquitectura experimental en tres etapas (Protocolo Fé)

Toda predicción cuantitativa se selló con **SHA-256 antes de ejecutar las simulaciones**, conservando intactos todos los fallos.

### Etapa 1 — Geometría causal, NEC, cuántica TFD/GJW y control mecánico 3D
- **Formalización (`lean/WormholeBlackHole.lean`, Lean 4.36.0):** `42` teoremas principales certificados con `#print axioms` (`+11` lemas auxiliares de anillo $\mathbb{Z}[i]$ y `2` privados), cubriendo Kruskal-Szekeres, cancelación de corrimiento y violación NEC en Morris-Thorne / Ellis-Bronnikov, pureza y *No-Signaling* CPTP de Kraus en $|\text{TFD}\rangle$, protocolo GJW, determinante de complemento de Schur y degeneración espectral $532 / (266/275) = 590 / (59/55) = 550\,\text{nm}$.
- **Simulación relativista (`sim/gr_wormhole.py` → `evidencia/gr_wormhole.json`):** `0/200` cruces causales $\text{III}\to\text{I}$ en Kruskal; `50/100` $\text{IV}\to\text{I}$ y `50/100` $\text{IV}\to\text{III}$ desde el agujero blanco; `50/50` rayos transmitidos ($b < r_0$) y `50/50` reflejados ($b > r_0$) en Ellis-Bronnikov con error de integral primera $\le 7.65\times 10^{-13}$ y acuerdo DOP853 vs cuadratura $\le 1.62\times 10^{-7}\,\text{rad}$.
- **Simulación cuántica (`sim/quantum_er_epr.py` → `evidencia/quantum_er_epr.json`):** `500` unitarias Haar $\mathrm{SU}(2)$ ($\|\Delta\rho_R\|_F \le 7.95\times 10^{-16}$) y `50` canales CPTP de Kraus ($\le 1.26\times 10^{-15}$); señal GJW en $\langle X_R \rangle = -\operatorname{sech}(\beta\Delta/2)$; información mutua gaussiana por complemento de Schur con error $\le 6.66\times 10^{-16}$.
- **Control mecánico (`sim/physika_throat_bench.py` → `evidencia/physika_throat_bench.json`, `Physika 0.2.0`):** `0/25` cruces contra barrera cerrada (`substeps=1` y `16`); `11/11` cruces por garganta abierta ($b \le 1.25\,\text{m}$, $r_0=1.50\,\text{m}$, radio sonda $0.20\,\text{m}$); `73` pares contrarrotativos con $|\phi_R + \phi_L| \le 3.55\times 10^{-15}\,\text{rad}$.

### Etapa 2 — Avalancha ciega de 3 cajas (`claude-opus-5-5`, `/pacto` + `/avalancha`)
Tres instancias aisladas (`stdin=DEVNULL`, sin red, `material/` de solo lectura verificado con `SELLO-entrada.sha256`, `HIPOTESIS-SELLADAS.md` sellado por cada agente antes de calcular, empaquetadas en sobres `.zip` POSIX inmutables):
- **`CAJA-A-KERR` (`KerrTeo.lean`, `23` teoremas):** horizontes $r_\pm$, ergosfera, divergencia $1/|\Delta| \propto 1/\varepsilon$ junto al horizonte interno de Cauchy $r_-$ (factor $1.958\times 10^5$ en $r_- + 10^{-6}M$), descubrimiento de la familia diofántica $t^2 - ts + s^2 = 3$ de agujeros negros de Kerr sub-extremales con órbitas fotónicas e impactos racionales exactos ($M=59\,582, a=35\,282 \Rightarrow r_{\text{pro}}=131\,192, r_{\text{retro}}=215\,822$), demostración de `todo_kerr_tiene_gemelo_teo` y `no_clasificador_topologia`, y contraste numérico $a/M=0.94$ (`0/2001` Kerr vs `2001/2001` Teo calibrado $r_0 = 1.821883\,M, J = 0.534124\,M^2$).
- **`CAJA-B-SCHUR-VIDA` (`HorizonSchurVida.lean`, `21` teoremas):** composición directa con `MeasuredBlock`, `SafeRound`, `ReversibleAffineXor` y `WormholeBlackHole`: cota exacta de ficha $N \le 2^k M$, *scrambler* reversible de 0 ancillas $F_{k,73,36}$ frente a pérdida de pureza por traza parcial, reducción estricta del determinante de Schur en $N$ modos gaussianos $\iff \exists i, b_i \neq 0$, regla de abstención prudente ante ambigüedad astrofísica (forzar el perfil local cuesta `+12` en peor caso), curva de Page de 8 qubits (`64` estados Haar, error medio `0.0059 bits`) y protocolo de Hayden-Preskill (`1.9691` de `2.0000 bits` recuperados con $\Delta k = 3$ qubits nuevos).
- **`CAJA-C-SUBRINGS-EHT` (`SubringsEHT.lean`, `22` teoremas):** jerarquía telescópica de subanillos, `nulo_rompe_gemelos` frente a `flujo_total_gemelos`, invarianza de fase de cierre VLBI ante errores arbitrarios de estación, ruptura de simetría de $180^\circ$ por el bispectro ($\operatorname{Im} B \neq 0$), convergencia a $e^{-\pi} \approx 0.0432139$ en Schwarzschild (`-0.0201 %` en $n=3\to 4$), Ellis reflejada (`-0.0179 %`) y Ellis transmitida (`+0.0179 %`, **por encima**), y contraste contra las `45,623` visibilidades EHT 2017 de M87*.

### Etapa 3 — Trazador de rayos 3D con cruce ZAMO de garganta, subanillos 3D fuera del ecuador e Índice Maestro Lean
- **Motor C++17 (`video3d/raytracer3d_v2_traversal.cpp` → `raytracer3d_v2_traversal.dll`):**
  - Integra en 3D completo (sin costuras polares) geodésicas nulas de **Kerr en tiempo de Mino** ($a/M = 0.94$) y del **agujero de gusano rotante de Teo / Ellis-Bronnikov** con coordenada propia firmada $\ell \in (-\infty, +\infty)$ y arrastre de marco $\omega(\ell) = 2J / (\ell^2 + r_0^2)^{3/2}$.
  - Incorpora una **tétrada local ZAMO exacta** válida incluso en plena garganta en rotación ($\ell_{\text{cam}} = 0, J \neq 0$):
    $$E_{\text{ZAMO}} = \frac{1}{N(\ell_0) + \omega(\ell_0)\,R_0 \sin\theta_0 \, n_\phi}, \quad |H(t=0)| = 5.551\times 10^{-17}, \quad \max_{\text{cruce}} |H(t)| = 2.681\times 10^{-14}$$
    permitiendo volar continuamente con la cámara desde $\ell = +20\,M$ (Universo 1), atravesar el anillo de garganta $\ell = 0$ ($R = r_0 = 3\sqrt{3}\,M$) y emerger en $\ell = -20\,M$ (Universo 2) mirando hacia ambos discos y ambos cielos asintóticos.
- **Mediciones 3D fuera del plano ecuatorial (`video3d/measure_subrings_3d.py` → `evidencia/subrings_3d_kerr_teo.json`):**
  1. **Resolución 3D completa del fallo `PA2` (sombra polar vs. cuerda ecuatorial en Kerr $a/M=0.94$):**
     | Inclinación $\theta_{\text{obs}}$ | Cuerda horizontal $D_{\text{horiz}}$ ($M$) | $\Delta D_{\text{horiz}}$ vs $6\sqrt{3}M$ | Diámetro vertical máx. $D_{\text{vert,max}}$ ($M$) | $\Delta D_{\text{vert,max}}$ vs $6\sqrt{3}M$ | Acuerdo RK4 3D vs Bardeen ($M$) |
     |---:|---:|---:|---:|---:|---:|
     | `17.0°` (tipo M87*) | `9.7278` | `-6.39 %` | **`9.8338`** | `-5.37 %` | `2.25×10⁻³` |
     | `55.0°` | `9.5586` | `-8.02 %` | **`10.2150`** | `-1.71 %` | `2.85×10⁻³` |
     | `76.0°` | `9.5402` | `-8.20 %` | **`10.3622`** | `-0.29 %` | `2.03×10⁻³` |
     | `89.5°` (casi canto) | `9.5361` | `-8.24 %` | **`10.3923`** | `-0.0004 %` | `3.32×10⁻³` |
     De canto ($\theta_{\text{obs}} = 90^\circ$), `Subrings3DKerrTeo.lean` demuestra algebraicamente en $\mathbb{Z}[M,a,r]$ que $D_{\text{vert}}^2(r) \le 108\,M^2$ **globalmente para todo espín sub-extremal $|a| \le M$ y todo $r$**, alcanzando su máximo exacto en la órbita fotónica esférica $r = 3M$ ($\alpha = +2a$) donde vale **idénticamente $6\sqrt{3}\,M \approx 10.392305\,M$ para todo espín $a$**, dentro de `[9.80, 10.45] M`, mientras la cuerda ecuatorial horizontal se encoge hasta `9.5411 M` (`-8.19 %`) en $a/M = 0.94$ y `9 M` (`-13.4 %`) en $a = M$.
  2. **Conservación 3D de la asimetría por encima / por debajo en garganta rotante ($a_{\text{eff}} = 0.94$):** en las **6 de 6** direcciones medidas fuera del ecuador ($\theta_{\text{obs}} \in \{17^\circ, 76^\circ\} \times \{\text{prógrado } 180^\circ, \text{polar norte } 90^\circ, \text{retrógrado } 0^\circ\}$), el cociente de subanillos transmitidos $\varepsilon_{n+1}^{\text{trans}}/\varepsilon_n^{\text{trans}}$ supera estrictamente al reflejado $\varepsilon_{n+1}^{\text{refl}}/\varepsilon_n^{\text{refl}}$ y ambos convergen monótonamente al mismo factor anisótropo $e^{-\gamma(\psi)}$ desde lados opuestos (ej. polar norte a $17^\circ$ con $e^{-\gamma} \approx 0.043494$: en $n=3\to 4$ transmitido `0.043922` vs reflejado `0.043063`; en $n=4\to 5$ transmitido `0.043519` vs reflejado `0.043469`).
  3. **Inversión del gradiente 3D prógrado-retrógrado entre Kerr y Teo (resolución de la conjetura 7 de `CAJA-A`):** a $\theta_{\text{obs}} = 76^\circ, a/M = 0.94$, en Kerr el factor de desmagnificación es mayor en el borde prógrado que en el retrógrado ($e^{-\gamma_{\text{pro}}} = 0.04782 > e^{-\gamma_{\text{retro}}} = 0.04380$; RK4 3D $n=3\to 4$: `0.04769 > 0.04311`), mientras que en Teo de garganta constante $r_0$ el arrastre de marco invierte el signo ($q_{\text{pro}} = 0.02519\text{–}0.02550 < q_{\text{retro}} = 0.08110\text{–}0.08361$), rompiendo la degeneración de `Gemelos`.
- **Nuevo módulo formal (`lean/Subrings3DKerrTeo.lean`, Lean 4.36.0):** `15` teoremas públicos verificados (`exit=0`, `0 sorry`, axiomas usados $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$), formalizando el post-mortem entero exacto de `PA2`, la brecha bilateral finita $2 p \kappa \varepsilon^2$ con colapso asintótico en `Gemelos`, y el teorema `subring_gradient_breaks_silhouette_twins` + `witness_inc76_breaks_twins`.

---

## 3. Registro íntegro de fallos honestos y refutaciones conservadas

En cumplimiento estricto de `pacto` y `caja-negra`, ninguna predicción sellada fue editada tras medir:

| Origen | ID | Qué se predijo antes de medir | Qué dio el experimento real | Diagnóstico físico / matemático |
|---|---|---|---|---|
| Etapa 1 (`PREDICCION-SELLADA.md`) | **`G5`** (`FALLA`) | En Schwarzschild ($10M \to 2.001M$) $\Delta t > 3\Delta\tau$; en Ellis nulo $\Delta t = \Delta\tau = 20$ | $\Delta t = 56.527, \Delta\tau = 33.700$ ($\Delta t/\Delta\tau = 1.677 < 3$; solo supera $3$ más cerca de $2M$, p. ej. $61.13$ en $2.0001M$). En rayo nulo $\Delta\tau = 0$ ($\Delta t = \Delta\lambda = 20$) | La divergencia logarítmica $-2M\ln(r/2M-1)$ es suave en $2.001M$, y confundir parámetro afín $\lambda$ con tiempo propio $\tau$ en geodésica nula es un error conceptual. |
| Etapa 1 (`PREDICCION-SELLADA.md`) | **`Q4`** (`FALLA`) | Con acoplamiento GJW $g=\pi/4$ tras $R_x(\pi/2)_L$, $|\Delta\langle Y_R\rangle| > 0.5$ | $|\Delta\langle Y_R\rangle| = 0.0$ exacto; la señal real emerge en el eje ortogonal **$\langle X_R\rangle = -\operatorname{sech}(\beta\Delta/2)$** (`-1.000`, `-0.887`, `-0.648`) | Fase cuántica rotada $90^\circ$ en la esfera de Bloch; demostrado formalmente en `gjw_with_coupling_transmits_signal`. |
| Etapa 2 (`PREDICCION-SELLADA-avalancha-bh3d.md`) | **`PA2`** (`FALLA`) | En Kerr $a/M=0.94$, diámetro ecuatorial $D \in [9.80, 10.45]\,M$ ($<6\,\%$) | $D_{\text{eq}} = 9.541147\,M$ (**`-8.1903 %`** vs $6\sqrt{3}\,M$) | La cuasi-constancia clásica $\sim 4\,\%$ de Bardeen aplica al diámetro **vertical polar** ($D_{\text{vert,max}} = 9.834\text{–}10.392\,M$), mientras la cuerda ecuatorial encoge hasta $9M$ ($-13.4\,\%$). Formalizado en `Subrings3DKerrTeo.lean`. |
| Etapa 2 (hipótesis internas `CAJA-B` / `CAJA-C`) | **`H1a`, `H3c`, `H3`** (`FALLA` interna) | `CAJA-B` `H1a`: $|S(\text{prefijo } k)-S(\text{prefijo } 8-k)|<10^{-10}$ por muestra; `H3c`: $S(R)$ no decreciente en $M$; `CAJA-C` `H3`: $\varepsilon_n(\text{Schw})/\varepsilon_n(\text{EB}) > 2$ | `H1a`: `0.0752 bits` entre prefijos no complementarios (`1.8×10⁻¹⁵` en el complemento real); `H3c`: ley de área con borde libre baja `0.08718 → 0.08065 bits`; `H3`: razón `1.9386` | Conservadas sin reinterpretar dentro de los sobres sellados de `CAJA-B` y `CAJA-C`. |
| Contraste empírico EHT 2017 M87* (`CAJA-C`) | **Refutación de $\eta = 0.35$** | Contraste de fracción de flujo central $\eta \in [0, 0.50]$ contra `45,623` visibilidades inter-sitio | $\eta = 0.35$ empeora $\chi^2$ en **`+347.79 %`** (fijo), **`+346.74 %`** ($V_0$ reopt.) y **`+67.44 %`** (todo reopt.); $\eta_{\max}(+10\,\%) = 0.0374\text{–}0.0583$ | El nulo observado en $3.71\,\text{G}\lambda$ ($0.053\,\text{Jy}$) refuta una garganta central brillante no atenuada en este modelo simétrico (con advertencia honesta: $\sqrt{\chi^2_{\text{red}}} = 4.328$ base). |

---

## 4. Índice Maestro Lean 4 (`742` teoremas verificados, `0 sorry`)

Conforme a la regla de auditoría (`ESTADO.md`: *«No sumar lemas auxiliares al recuento de conclusiones»*), el sincronizador `auditar_indice_maestro_lean.py` compila en directorios limpios aislados todos los módulos y contabiliza por separado los **teoremas principales certificados con `#print axioms`** (`742`) y los lemas/teoremas auxiliares (`+79` públicos auxiliares `+ 2` privados en módulos extendidos, `+ 13` `lemma`s en base):

| Módulo / Conjunto | Teoremas certificados (`#print axioms`) | Teoremas aux. públicos | Toolchain | Axiomas detectados | Estado |
|---|---:|---:|---|---|---|
| **Base canónica V.I.D.A.** (`conteo-lean.json`: `478` primarios + `53` `siblings_extra`; `492` públ. + `39` priv., excl. `13` `lemma`s) | **531** | — | Lean 4.36.0 | Estándar (`0 sorry`) | `PASS` |
| `ReversibleAffineXor.lean` (lógica reversible 0-ancilla $F_{2c+1,c}$, incl. $F_{73,36}$) | **35** | 68 | Lean 4.36.0 | `propext, Quot.sound` | `PASS` |
| `Universe2.lean` (óptica relativista, factor $g$ e identificabilidad) | **31** | 0 | Lean 4.37.0-rc1 | `propext, Classical.choice, Quot.sound` | `PASS` |
| `antivida_hadamard_duality.lean` (dualidad Hadamard y cuantización ortogonal) | **22** | 0 | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` | `PASS` |
| `WormholeBlackHole.lean` (Kruskal, NEC Morris-Thorne, Ellis, TFD/GJW, No-Signaling $\mathbb{Z}[i]$) | **42** | 11 *(+2 priv)* | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` | `PASS` |
| `KerrTeo.lean` (`CAJA-A`, Opus 5.5: Kerr, ergosfera, cónica $t^2-ts+s^2=3$, gemelos Teo) | **23** | 0 | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` | `PASS` |
| `HorizonSchurVida.lean` (`CAJA-B`, Opus 5.5: `MeasuredBlock`, $F_{73,36}$, Schur $N$-modos, `SafeRound`) | **21** | 0 | Lean 4.36.0 | `propext, Classical.choice, Quot.sound` | `PASS` |
| `SubringsEHT.lean` (`CAJA-C`, Opus 5.5: subanillos, nulo EHT, fase de cierre, bispectro $180^\circ$) | **22** | 0 | Lean 4.36.0 | `propext, Quot.sound` | `PASS` |
| `Subrings3DKerrTeo.lean` (Etapa 3D: post-mortem `PA2`, asimetría 3D encima/debajo, gradiente Kerr/Teo) | **15** | 0 | Lean 4.36.0 | `propext, Quot.sound` | `PASS` |
| **TOTAL VERIFICADO POR MÁQUINA** | **742** | *(+79 aux)* | Lean 4.36 / 4.37 | **Solo estándar (`0 sorry`)** | **100 % PASS** |

---

## 5. Huellas criptográficas SHA-256 de custodia y reproducibilidad

| Artefacto | SHA-256 |
|---|---|
| `PREDICCION-SELLADA.md` (Etapa 1) | `59e3dc13566c130f55b566964e387f8ec2707fda63d0a554870a5cb9d6b05d18` |
| `PREDICCION-SELLADA-avalancha-bh3d.md` (Etapa 2 orquestador) | `9d0ea2e7bcccd7081d4f9aaeb91aece71c32fad49974ffb00a94f6b453152ba7` |
| `CAJA-A-KERR/HIPOTESIS-SELLADAS.md` | `e6172fa6b5f6149970a10866ea1548b0ff0f0b62ecfce93c2d7094dea00cec5f` |
| `sobre-CAJA-A-KERR-20261219-0713.zip` (23 archivos POSIX) | `aef7dfb2a4b4fcc3e30ad2e53023700efc87ac7e1dbb59b483b66b7ca825b396` |
| `CAJA-A-KERR/KerrTeo.lean` | `b1bc0595deae1d305866d5a63237960883113f7b42d2131fc0594709dd9e33db` |
| `CAJA-B-SCHUR-VIDA/HIPOTESIS-SELLADAS.md` | `009a1f8499493c3e53d1b893a37873e5bd9885914a7317e24407691e4e5b8f38` |
| `sobre-CAJA-B-SCHUR-VIDA-20261219-0713.zip` (26 archivos POSIX) | `56dfa7105f2039e5ca25e424566672d81e0a7f260cddac1ea5e7bd02191aebb3` |
| `CAJA-B-SCHUR-VIDA/HorizonSchurVida.lean` | `6242f1887da22f2a7006ebb25d7a4664dd0c35ce7b84bb6da898027f308a9f6c` |
| `CAJA-C-SUBRINGS-EHT/HIPOTESIS-SELLADAS.md` | `2d3b51d231bc82bf36ec1f17cb136e19b8b87fe1942239382bdf577988f2f0af` |
| `sobre-CAJA-C-SUBRINGS-EHT-20261219-0713.zip` (28 archivos POSIX) | `d3806747f2de761b673805ed7cdbfb1129604e39b1cf38b4438bc037fcfd19c4` |
| `CAJA-C-SUBRINGS-EHT/SubringsEHT.lean` | `199badbc3b44d25cbb5a4d2570b6fd82134c58cef67cc5c0024a192cab8d1574` |
| `lean/WormholeBlackHole.lean` | `2a61596bd036d4c7b3fb89aad58919c7b54febee3435f56ef1cf2c31bd47b44d` |
| `lean/Subrings3DKerrTeo.lean` | `9ed6b9abb44e1c8738d053f789aa800aa7b96d5788c0df0653dda2cbd7cfd772` |
| `evidencia/subrings_3d_kerr_teo.json` | `8a330b46cca341dfb428f8ecb8c6e8c7f920d16d057624249f92242b04b26ad2` |
| `evidencia/indice-maestro-lean.json` (`742` teoremas verificados) | `6e2df873ee40a892d73c556390553f446cb7b2990b4dab2d913ee60b060b8a66` |
| `video3d/raytracer3d_v2_traversal.cpp` | `bfb48109e11b0230c10426045aa77d57016221239f9892c1ea36663e0260fc54` |
| `video3d/M87-Wormhole-3D-Protocolo-Fe.mp4` (`1080p24`, `114.0 s`, `1,180` cuadros 3D nativos) | `a106cbcf8b8e54cf8aee89c24455e185c0b8c3e21a5088eeb7926fd5567baecc` |
| `video3d/M87-Wormhole-3D-Protocolo-Fe.es.srt` | `3a455e29b4d84ab857e810227ea2570cf8101ff4e30ce5f3db37450f5a576819` |
| `conteo-lean.json` (`531` teoremas base V.I.D.A.) | `04ca0ac4956021f577c4890baf7cdc2d51ca73179b2fbcd7126601e3e253029a` |

---

## 6. Guía paso a paso para que terceros validen o refuten cada afirmación

### A. Cómo auditar y recompilar desde cero las pruebas en Lean 4
Desde la raíz de este repositorio (portable en Linux, macOS y Windows, sin internet, `1` hilo):
```bash
python verify_all.py
```
Este script compila desde cero en un directorio temporal limpio las dos cadenas completas de `Lean 4.36.0` (`lean/deps/Bases.lean -> lean/WormholeBlackHole.lean -> {KerrTeo, SubringsEHT, Subrings3DKerrTeo}` y `{MeasuredBlock, SafeRound, ReversibleAffineXor, WormholeBlackHole} -> HorizonSchurVida`), audita todos los `#print axioms`, comprueba las huellas SHA-256 de custodia, verifica `docs/index.html` (`0` URLs externas) y, si hay compilador `clang++`/`g++`, compila `raytracer3d/raytracer3d_v2_traversal.cpp` y verifica `verify_zamo_throat_3d`.
- **Criterio de validación:** `123` teoremas relativistas/cuánticos/Avalancha + `35` de `ReversibleAffineXor` (`158` certificados compilados directamente aquí, parte del índice maestro de `742` teoremas en `evidencia/indice-maestro-lean.json`), `0` tokens prohibidos, `0 sorryAx`, y todos los axiomas reportados por `#print axioms` dentro de `{propext, Classical.choice, Quot.sound}`.
- **Cómo refutarlo:** encontrar un solo `sorryAx`, `Lean.ofReduceBool` (`native_decide`), `axiom` propio, o demostrar que alguna definición física discreta contradice la ecuación continua que modela (por ejemplo, verificando la homogeneidad de `polarPhotonCubic` y `polarDiamSqNum`/`polarDiamSqDen` frente a las ecuaciones de Bardeen 1973).

### B. Cómo reproducir o atacar el trazador geodésico 3D C++17 y los subanillos fuera del ecuador
```bash
# Windows (llvm-mingw / clang++):
clang++ -O3 -std=c++17 -shared -static raytracer3d/raytracer3d_v2_traversal.cpp -o raytracer3d/raytracer3d_v2_traversal.dll
# Linux / macOS:
clang++ -O3 -std=c++17 -shared -fPIC -pthread raytracer3d/raytracer3d_v2_traversal.cpp -o raytracer3d/raytracer3d_v2_traversal.so

python raytracer3d/measure_subrings_3d.py
```
*(Nota en Windows: el flag `-static` enlaza estáticamente `libc++`/`libwinpthread` de `llvm-mingw` para que `ctypes.CDLL` cargue la DLL sin requerir `PATH` del compilador).*
- **Criterio de validación:**
  1. Error hamiltoniano de la tétrada ZAMO en $\ell = 0$ (`verify_zamo_throat_3d`): $|H(t=0)| < 10^{-14}$ y $\max |H(t)| < 10^{-9}$ al cruzar a $\ell < 0$.
  2. Diferencia entre bisección geodésica 3D RK4 y curva crítica analítica de Bardeen en $a/M = 0.94$ ($\theta_{\text{obs}} \in \{17^\circ, 55^\circ, 76^\circ, 89.5^\circ\}$): $< 4\times 10^{-3}\,M$.
  3. En las 6 direcciones 3D del gusano rotante de Teo, $\varepsilon_{n+1}^{\text{trans}}/\varepsilon_n^{\text{trans}} > \varepsilon_{n+1}^{\text{refl}}/\varepsilon_n^{\text{refl}}$ convergiendo desde arriba y desde abajo respectivamente.
- **Cómo refutarlo o extenderlo:**
  - La inversión del gradiente prógrado-retrógrado ($q_{\text{pro}} < q_{\text{retro}}$) se midió en la métrica de Teo de **garganta constante** $R(\ell) = \sqrt{\ell^2 + r_0^2}$ con $\omega(\ell) = 2J/R^3$. Un crítico puede construir una métrica de gusano rotante con función de forma dependiente del ángulo polar $r_0(\theta)$ (tipo Damour-Solodukhin rotante o Kerr-like wormhole con parámetro $\lambda_{\text{DS}} \to 0$) y comprobar a partir de qué deformación multipolar el gradiente de subanillos 3D imita también el signo de Kerr ($q_{\text{pro}} > q_{\text{retro}}$).

### C. Cómo reproducir o atacar el contraste con datos públicos del EHT 2017 M87*
Los datos públicos originales del EHT (`2019-D01-01`, Stokes I calibrado `HOPS netcal`, 8 archivos CSV con `51,119` visibilidades totales y `45,623` inter-sitio con $\rho \ge 0.1\,\text{G}\lambda$) están disponibles en:
- Repositorio oficial EHT: `https://github.com/eventhorizontelescope/2019-D01-01` (`doi:10.25739/g85n-f134`).
- **Cómo refutar o refinar nuestra cota $\eta_{\max} \le 0.0374\text{–}0.0583$:**
  1. Nuestro contraste en `CAJA-C` usó deliberadamente un modelo analítico mínimo de **anillo gaussiano simétrico + disco central uniforme** ($R_{\text{in}} = 0.75 R_0$) ajustado solo a amplitudes con $\sigma$ térmico (donde el ajuste base ya tiene $\sqrt{\chi^2_{\text{red}}} = 4.328$ por la asimetría Doppler real de M87* y ganancias sistemáticas).
  2. Para poner a prueba si una garganta con corrimiento al rojo extremo ($\Delta\Phi \ll -1$) o perfil anular asimétrico ($m=1$ crescent model + ganancias por estación + fases de cierre / bispectro) relaja o endurece la cota sobre $\eta$, basta sustituir el modelo simétrico por un *m-ring* de orden $m=1,2$ con `eht-imaging` o `Comrade.jl` sobre los mismos 8 CSV públicos: si un modelo con $\chi^2_{\text{red}} \approx 1.0$ admite $\eta > 0.10$ sin rellenar el nulo de $3.71\,\text{G}\lambda$, nuestra cota simétrica queda superada; si exige $\eta < 0.03$, la refutación del relleno central se fortalece aún más.

### D. Cómo reproducir las simulaciones GR, cuántica, `Physika 0.2.0` y la película 3D 1080p24
```bash
python sim/gr_wormhole.py
python sim/quantum_er_epr.py
python sim/physika_throat_bench.py      # requiere physika 0.2.0 (control mecánico newtoniano)
python raytracer3d/generate_film_3d.py  # requiere FFmpeg + pista de dominio público de Erik Satie (AUDIO_FLAC)
```

---

## 7. Créditos científicos, técnicos y artísticos

1. ** Dra. Katherine «Katie» Bouman y la Colaboración Event Horizon Telescope (EHT):** agradecimiento en primer lugar a la Dra. Katie Bouman y a los 348 investigadores, ingenieros, observadores y personal de los ocho observatorios del arreglo EHT 2017 (**ALMA, APEX, IRAM 30 m, James Clerk Maxwell Telescope, Gran Telescopio Milimétrico Alfonso Serrano en México, Submillimeter Array, Submillimeter Telescope y South Pole Telescope**) por las observaciones abiertas en radio (`1.3 mm`) de M87* (`doi:10.25739/g85n-f134`, *ApJL* `10.3847/2041-8213/ab0ec7`, `10.3847/2041-8213/ab0c96`). Este estudio y su película 3D son independientes y estos créditos no implican respaldo alguno por parte de la Dra. Bouman ni del EHT.
2. **Estándar colorimétrico CIE 1931 2°:** Comisión Internacional de Iluminación (`doi:10.25039/CIE.DS.xvudnb9b`, CC BY-SA 4.0) para la conversión espectral simulada (`590 nm` / `532 nm` desplazados por factor relativista $g$).
3. **Física teórica de referencia:** A. Einstein, K. Schwarzschild, M. D. Kruskal, G. Szekeres, R. P. Kerr, J. M. Bardeen (1973), H. G. Ellis (1973), K. A. Bronnikov (1973), M. S. Morris & K. S. Thorne (1988), E. Teo (1998), J. Maldacena & L. Susskind (2013), P. Gao, D. L. Jafferis & A. C. Wall (2017), D. N. Page (1993), P. Hayden & J. Preskill (2007), S. E. Gralla, D. E. Holz & R. M. Wald (2019), M. D. Johnson et al. (2020).
4. **Simulación física y herramientas de código abierto:** Ravi Parikh y el equipo de Voyager (`Physika 0.2.0`), Jorrit Rouwe (`Jolt Physics 5.7.0`), Andrew Chael y colaboradores (`eht-imaging`), comunidad de **Lean 4** (`leanprover/lean4` `4.36.0` / `4.37.0-rc1` y `Mathlib`), LLVM/Clang (`C++17`), Python (`NumPy`, `SciPy`, `Pillow`), `FFmpeg` / `x264`.
5. **Música de dominio público:** **Erik Satie**, *Gymnopédie No. 1* (1888), transcripción de dominio público de Evin Robertson para Mutopia Project (`U2-Satie.flac` del proyecto Universo 2).
6. **Aviso `Made with AI`:** código C++17/Python, pruebas formales en Lean 4, auditoría ciega en 3 cajas (`Claude Opus 5.5` bajo Protocolo Fé) y composición audiovisual asistidos por Claude Opus 5.5, OpenAI Codex y Google Antigravity / Gemini.
7. **Pregunta original, pintura del perfil del segundo lado, diseño del Protocolo Fé y coordinación:** **Miguel**.
