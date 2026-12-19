import Bases
import WormholeBlackHole

/-!
# Kerr ecuatorial vs garganta rotante de Teo (Lean 4.36.0, solo núcleo + material/)

Aritmética entera exacta (`Int`). Sin `Float`, sin `sorry`, sin axiomas nuevos.

Bloques:
* (a) Polinomio de horizontes `Δ = r² - 2Mr + a²`, Vieta y orden sub-extremal.
* (b) Ergosfera `r² - 2Mr + a² cos²θ` (cos²θ = cn/cd) frente a `Δ`.
* (c) Asimetría prógrada/retrógrada de Teo: anchura invariante, centroide desplazado.
* (d) `Δ` cerca del horizonte interno frente a `g_tt` de la garganta (nunca se anula).
* (e) Testigo entero de Kerr con órbitas fotónicas EXACTAS (R = R' = 0) y su gemelo
      de Teo con idéntica lectura exterior `(D, 2·δx)`: `gemelos_impiden_deshacer`.

Límite: es un modelo algebraico de la lectura ecuatorial. No dice nada de la
transmisión interior de la sombra ni de los subanillos, que sí distinguirían.
-/

namespace KerrTeo

-- ============================================================================
-- (a) POLINOMIO DE HORIZONTES DE KERR
-- ============================================================================

/-- `Δ(M, a, r) = r² - 2·M·r + a²`. Sus raíces son los horizontes. -/
def delta (M a r : Int) : Int := r * r - 2 * M * r + a * a

/-- Vieta: si `r₊ + r₋ = 2M` y `r₊·r₋ = a²`, entonces `Δ = (r - r₊)(r - r₋)`. -/
theorem delta_vieta_factor (M a rp rm r : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a) :
    delta M a r = (r - rp) * (r - rm) := by
  unfold delta; grind

/-- Ambos horizontes anulan `Δ`. -/
theorem delta_vanishes_at_roots (M a rp rm : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a) :
    delta M a rp = 0 ∧ delta M a rm = 0 := by
  constructor
  · rw [delta_vieta_factor M a rp rm rp hs hp]; simp
  · rw [delta_vieta_factor M a rp rm rm hs hp]; simp

/-- Orden sub-extremal: `0 < a < M` ⇒ `0 < r₋ < M < r₊ < 2M`. -/
theorem subextremal_order (M a rp rm : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a) (hle : rm ≤ rp)
    (ha : 0 < a) (haM : a < M) :
    0 < rm ∧ rm < M ∧ M < rp ∧ rp < 2 * M := by
  have ha2 : 0 < a * a := Int.mul_pos ha ha
  -- r₋ > 0: si r₋ ≤ 0, como r₊ ≥ 0, el producto sería ≤ 0.
  have hrm : 0 < rm := by
    apply Int.lt_of_not_ge
    intro h
    have hrp : 0 ≤ rp := by omega
    have : rp * rm ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hrp h
    omega
  -- r₋ < M: si r₋ = M entonces r₊ = M y a² = M², imposible con a < M.
  have hrmM : rm < M := by
    apply Int.lt_of_not_ge
    intro hge
    have h : rm = M := by omega
    have hrp : rp = M := by omega
    rw [hrp, h] at hp
    have h1 : a * a < M * a := Int.mul_lt_mul_of_pos_right haM ha
    have h2 : M * a < M * M := Int.mul_lt_mul_of_pos_left haM (by omega)
    omega
  exact ⟨hrm, hrmM, by omega, by omega⟩

/-- Testigo entero: `M = 5, a = 4` tiene horizontes `r₊ = 8`, `r₋ = 2`. -/
theorem kerr_integer_horizons_witness :
    (∀ r : Int, delta 5 4 r = (r - 8) * (r - 2)) ∧
    (0 < (2:Int) ∧ (2:Int) < 5 ∧ (5:Int) < 8 ∧ (8:Int) < 2 * 5) := by
  refine ⟨fun r => delta_vieta_factor 5 4 8 2 r (by decide) (by decide), by decide⟩

-- ============================================================================
-- (b) ERGOSFERA (cos²θ = cn / cd, multiplicada por cd > 0)
-- ============================================================================

/-- `cd · (r² - 2Mr) + a² · cn` = `cd · (r² - 2Mr + a² cos²θ)`. -/
def ergo (M a cn cd r : Int) : Int := cd * (r * r - 2 * M * r) + a * a * cn

/-- Identidad: `cd·Δ - ergo = a²·(cd - cn) = cd·a²·sin²θ ≥ 0`. -/
theorem ergo_delta_gap (M a cn cd r : Int) :
    cd * delta M a r - ergo M a cn cd r = a * a * (cd - cn) := by
  unfold delta ergo; grind

/-- En el ecuador (`cn = 0`) la ergosfera es `r = 2M`. -/
theorem ergo_equator_root_two_M (M a cd : Int) : ergo M a 0 cd (2 * M) = 0 := by
  unfold ergo; grind

/-- En los polos (`cn = cd`) la ergosfera toca el horizonte: `ergo = cd·Δ`. -/
theorem ergo_poles_touch_horizon (M a cd r : Int) :
    ergo M a cd cd r = cd * delta M a r := by
  unfold ergo delta; grind

/-- Ecuador sub-extremal con `a ≠ 0`: `r_ergo = 2M > r₊`, `Δ(2M) = a² > 0`
    y en `r₊` el integrando de la ergosfera es negativo (r₊ está dentro de la ergorregión). -/
theorem ergo_equator_outside_horizon (M a rp rm : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a) (hle : rm ≤ rp)
    (ha : 0 < a) (haM : a < M) :
    rp < 2 * M ∧ delta M a (2 * M) = a * a ∧ 0 < delta M a (2 * M) ∧
    ergo M a 0 1 rp < 0 := by
  obtain ⟨hrm, _, hMrp, hrp2⟩ := subextremal_order M a rp rm hs hp hle ha haM
  have hd : delta M a (2 * M) = a * a := by unfold delta; grind
  refine ⟨hrp2, hd, by rw [hd]; exact Int.mul_pos ha ha, ?_⟩
  have he : ergo M a 0 1 rp = rp * (rp - 2 * M) := by unfold ergo; grind
  rw [he]
  exact Int.mul_neg_of_pos_of_neg (by omega) (by omega)

-- ============================================================================
-- (c) ASIMETRÍA PRÓGRADA / RETRÓGRADA DE TEO  (w = wn / wd, escalado por wd)
-- ============================================================================

def bPro (r0 wn wd : Int) : Int := r0 * (wd - wn)
def bRetro (r0 wn wd : Int) : Int := r0 * (wd + wn)

/-- Anchura total `b_retro + |b_pro| = 2·r0` (escalada por wd): no depende del giro `wn`. -/
theorem teo_width_invariant (r0 wn wn' wd : Int) :
    bRetro r0 wn wd + bPro r0 wn wd = 2 * r0 * wd ∧
    bRetro r0 wn wd + bPro r0 wn wd = bRetro r0 wn' wd + bPro r0 wn' wd := by
  unfold bRetro bPro; constructor <;> grind

/-- Centroide: `(b_retro - |b_pro|)/2 = r0·w` (escalado por wd). -/
theorem teo_centroid_shift (r0 wn wd : Int) :
    bRetro r0 wn wd - bPro r0 wn wd = 2 * (r0 * wn) := by
  unfold bRetro bPro; grind

/-- Dentro de la familia de Teo la lectura sí identifica `(r0, w)` (con `wd > 0`, `r0 > 0`):
    la falta de identificabilidad es ENTRE familias, no dentro de Teo. -/
theorem teo_readout_injective (r0 r0' wn wn' wd : Int) (hwd : 0 < wd) (hr0 : 0 < r0)
    (hW : bRetro r0 wn wd + bPro r0 wn wd = bRetro r0' wn' wd + bPro r0' wn' wd)
    (hC : bRetro r0 wn wd - bPro r0 wn wd = bRetro r0' wn' wd - bPro r0' wn' wd) :
    r0 = r0' ∧ wn = wn' := by
  rw [(teo_width_invariant r0 wn wn wd).1, (teo_width_invariant r0' wn' wn' wd).1] at hW
  rw [teo_centroid_shift, teo_centroid_shift] at hC
  have h1 : r0 * wd = r0' * wd := by grind
  have hr : r0 = r0' := Int.eq_of_mul_eq_mul_right (by omega) h1
  subst hr
  have h2 : r0 * wn = r0 * wn' := by grind
  exact ⟨rfl, Int.eq_of_mul_eq_mul_left (by omega) h2⟩

-- ============================================================================
-- (d) HORIZONTE INTERNO FRENTE A GARGANTA SIN HORIZONTE
-- ============================================================================

/-- Entre horizontes `Δ < 0` (región II de Kerr). -/
theorem delta_neg_between_horizons (M a rp rm r : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a) (h1 : rm < r) (h2 : r < rp) :
    delta M a r < 0 := by
  rw [delta_vieta_factor M a rp rm r hs hp, Int.mul_comm]
  exact Int.mul_neg_of_pos_of_neg (by omega) (by omega)

/-- Fuera del horizonte externo `Δ > 0`. -/
theorem delta_pos_outside_outer (M a rp rm r : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a) (hle : rm ≤ rp) (h : rp < r) :
    0 < delta M a r := by
  rw [delta_vieta_factor M a rp rm r hs hp]
  exact Int.mul_pos (by omega) (by omega)

/-- Exacto cerca de `r₋`: `Δ(r₋ + ε) = ε·(ε - (r₊ - r₋))`, que tiende a 0 linealmente. -/
theorem delta_near_inner_exact (M a rp rm e : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a) :
    delta M a (rm + e) = e * (e - (rp - rm)) := by
  rw [delta_vieta_factor M a rp rm (rm + e) hs hp]; grind

/-- Al acercarse a `r₋` por encima, `|Δ|` decrece estrictamente (⇒ `1/|Δ|` crece):
    si `0 < ε₁ < ε₂` y `ε₁ + ε₂ < r₊ - r₋`, entonces `Δ(r₋+ε₂) < Δ(r₋+ε₁) < 0`. -/
theorem delta_shrinks_toward_inner (M a rp rm e1 e2 : Int)
    (hs : rp + rm = 2 * M) (hp : rp * rm = a * a)
    (h1 : 0 < e1) (h12 : e1 < e2) (hsum : e1 + e2 < rp - rm) :
    delta M a (rm + e2) < delta M a (rm + e1) ∧ delta M a (rm + e1) < 0 := by
  rw [delta_near_inner_exact M a rp rm e2 hs hp, delta_near_inner_exact M a rp rm e1 hs hp]
  have hdiff : e2 * (e2 - (rp - rm)) - e1 * (e1 - (rp - rm))
      = (e2 - e1) * (e1 + e2 - (rp - rm)) := by grind
  have hneg : (e2 - e1) * (e1 + e2 - (rp - rm)) < 0 :=
    Int.mul_neg_of_pos_of_neg (by omega) (by omega)
  have hneg1 : e1 * (e1 - (rp - rm)) < 0 := Int.mul_neg_of_pos_of_neg h1 (by omega)
  exact ⟨by omega, hneg1⟩

/-- Numerador de `g_tt` de una garganta tipo Teo con lapso racional `N = r/(r + r0)`
    (sustituto racional de `exp(-r0/r)`: positivo y finito para `r ≥ r0`, → 1 en ∞).
    `g_tt = -N² = -(r²)/(r + r0)²`. -/
def teoGttNum (r : Int) : Int := -(r * r)

/-- La garganta atravesable no tiene horizonte: `g_tt < 0` y nunca se anula para `r ≥ r0 > 0`,
    al contrario que `Δ`, que se anula en `r₋` y `r₊`. -/
theorem teo_gtt_never_vanishes (r0 r : Int) (h0 : 0 < r0) (h : r0 ≤ r) :
    teoGttNum r < 0 ∧ 0 < (r + r0) * (r + r0) := by
  unfold teoGttNum
  have hr : 0 < r := by omega
  exact ⟨by have := Int.mul_pos hr hr; omega, Int.mul_pos (by omega) (by omega)⟩

-- ============================================================================
-- (e) TESTIGO ENTERO DE KERR Y GEMELOS EXTERIORES
-- ============================================================================

/-- Potencial radial de geodésicas nulas ecuatoriales de Kerr (E = 1, L = b):
    `R(r) = ((r² + a²) - a·b)² - Δ·(b - a)²`. Órbita circular de fotones ⇔ `R = R' = 0`. -/
def Rnull (M a b r : Int) : Int := ((r * r + a * a) - a * b) ^ 2 - delta M a r * (b - a) ^ 2

/-- Derivada `dR/dr`. -/
def dRnull (M a b r : Int) : Int :=
  2 * ((r * r + a * a) - a * b) * (2 * r) - (2 * r - 2 * M) * (b - a) ^ 2

/-- Agujero negro de Kerr con los datos de sus dos órbitas fotónicas ecuatoriales:
    `xp = √(M·r_pro)`, `xr = √(M·r_retro)` (enteros en el testigo). -/
structure AgujeroNegroKerr where
  M : Int
  a : Int
  xp : Int
  xr : Int
deriving DecidableEq

/-- |b| prógrado y retrógrado: `b = 3√(M r) ∓ a`. -/
def AgujeroNegroKerr.bPro (k : AgujeroNegroKerr) : Int := 3 * k.xp - k.a
def AgujeroNegroKerr.bRet (k : AgujeroNegroKerr) : Int := 3 * k.xr + k.a

/-- Garganta rotante de Teo descrita por `dos_r0 = 2·r0` y `dos_s = 2·r0·w`:
    `2|b_pro| = dos_r0 - dos_s`, `2 b_retro = dos_r0 + dos_s`. -/
structure GusanoRotanteTeo where
  dos_r0 : Int
  dos_s : Int
deriving DecidableEq

inductive Objeto where
  | kerr : AgujeroNegroKerr → Objeto
  | teo : GusanoRotanteTeo → Objeto
deriving DecidableEq

inductive Topologia where
  | horizonte
  | garganta
deriving DecidableEq

def topologia : Objeto → Topologia
  | .kerr _ => .horizonte
  | .teo _ => .garganta

/-- Lectura exterior ecuatorial: `(D, 2·δx)` con `D = b_retro + |b_pro|`,
    `2·δx = b_retro - |b_pro|`. Nada más (ni transmisión interior ni subanillos). -/
def lectura : Objeto → Int × Int
  | .kerr k => (k.bRet + k.bPro, k.bRet - k.bPro)
  | .teo t => (t.dos_r0, t.dos_s)

/-- Testigo entero (escala doble de M = 31³): `M = 59582`, `a = 35282` (a/M ≈ 0.5922),
    `r_pro = xp²/M = 131192`, `r_retro = xr²/M = 215822`. -/
def kerrEj : AgujeroNegroKerr := ⟨59582, 35282, 88412, 113398⟩

/-- Las dos órbitas son EXACTAS: `R = R' = 0` con `b_pro = 229954` y `b_retro = -375476`,
    y el agujero es sub-extremal `0 < a < M`. -/
theorem kerr_photon_orbits_exact :
    kerrEj.M * 131192 = kerrEj.xp * kerrEj.xp ∧
    kerrEj.M * 215822 = kerrEj.xr * kerrEj.xr ∧
    kerrEj.bPro = 229954 ∧ kerrEj.bRet = 375476 ∧
    Rnull 59582 35282 229954 131192 = 0 ∧ dRnull 59582 35282 229954 131192 = 0 ∧
    Rnull 59582 35282 (-375476) 215822 = 0 ∧ dRnull 59582 35282 (-375476) 215822 = 0 ∧
    0 < kerrEj.a ∧ kerrEj.a < kerrEj.M := by
  decide

/-- Gemelo de Teo calibrado sobre cualquier Kerr: misma `(D, 2δx)`. -/
def teoCalibrado (k : AgujeroNegroKerr) : GusanoRotanteTeo :=
  ⟨k.bRet + k.bPro, k.bRet - k.bPro⟩

/-- Para TODO Kerr existe un Teo con idéntica lectura exterior (gemelos). -/
theorem todo_kerr_tiene_gemelo_teo (k : AgujeroNegroKerr) :
    Gemelos lectura (.kerr k) (.teo (teoCalibrado k)) := by
  refine ⟨(by intro h; cases h), rfl⟩

/-- El gemelo calibrado es admisible como Teo (`0 ≤ w < 1`) si `0 < |b_pro| ≤ b_retro`. -/
theorem teo_calibrado_admisible (k : AgujeroNegroKerr) (h1 : 0 < k.bPro) (h2 : k.bPro ≤ k.bRet) :
    0 ≤ (teoCalibrado k).dos_s ∧ (teoCalibrado k).dos_s < (teoCalibrado k).dos_r0 := by
  unfold teoCalibrado; constructor <;> simp <;> omega

/-- Par concreto: Kerr entero exacto y su Teo `(2r0, 2s) = (605430, 145522)`. -/
theorem gemelos_kerr_teo_concretos :
    Gemelos lectura (.kerr kerrEj) (.teo ⟨605430, 145522⟩) ∧
    lectura (.kerr kerrEj) = (605430, 145522) := by
  refine ⟨⟨(by intro h; cases h), by decide⟩, by decide⟩

/-- Aplicación de `gemelos_impiden_deshacer`: ninguna `R` reconstruye el objeto desde `(D, 2δx)`. -/
theorem lectura_no_se_deshace : ¬ ∃ R : Int × Int → Objeto, Deshace lectura R :=
  gemelos_impiden_deshacer lectura _ _ (todo_kerr_tiene_gemelo_teo kerrEj)

/-- Ningún clasificador determinista sobre `(D, 2δx)` recupera la topología. -/
theorem no_clasificador_topologia :
    ¬ ∃ C : Int × Int → Topologia, ∀ o, C (lectura o) = topologia o := by
  intro ⟨C, hC⟩
  have h1 := hC (.kerr kerrEj)
  have h2 := hC (.teo (teoCalibrado kerrEj))
  have hl : lectura (.kerr kerrEj) = lectura (.teo (teoCalibrado kerrEj)) :=
    (todo_kerr_tiene_gemelo_teo kerrEj).2
  rw [hl, h2] at h1
  cases h1

/-- Versión vía `Bases`: la composición `topologia`-lectura tiene gemelos en la lectura,
    y tampoco un preprocesado reversible del objeto los elimina (T2 de Bases). -/
theorem preprocesado_reversible_no_salva (despues : Int × Int → Int × Int) :
    ¬ ∃ R : Int × Int → Objeto, Deshace (fun o => despues (lectura (id o))) R :=
  flujo_reversible_no_salva_gemelos lectura id id despues (fun _ => rfl) _ _
    (todo_kerr_tiene_gemelo_teo kerrEj)

end KerrTeo

#print axioms KerrTeo.delta_vieta_factor
#print axioms KerrTeo.delta_vanishes_at_roots
#print axioms KerrTeo.subextremal_order
#print axioms KerrTeo.kerr_integer_horizons_witness
#print axioms KerrTeo.ergo_delta_gap
#print axioms KerrTeo.ergo_equator_root_two_M
#print axioms KerrTeo.ergo_poles_touch_horizon
#print axioms KerrTeo.ergo_equator_outside_horizon
#print axioms KerrTeo.teo_width_invariant
#print axioms KerrTeo.teo_centroid_shift
#print axioms KerrTeo.teo_readout_injective
#print axioms KerrTeo.delta_neg_between_horizons
#print axioms KerrTeo.delta_pos_outside_outer
#print axioms KerrTeo.delta_near_inner_exact
#print axioms KerrTeo.delta_shrinks_toward_inner
#print axioms KerrTeo.teo_gtt_never_vanishes
#print axioms KerrTeo.kerr_photon_orbits_exact
#print axioms KerrTeo.todo_kerr_tiene_gemelo_teo
#print axioms KerrTeo.teo_calibrado_admisible
#print axioms KerrTeo.gemelos_kerr_teo_concretos
#print axioms KerrTeo.lectura_no_se_deshace
#print axioms KerrTeo.no_clasificador_topologia
#print axioms KerrTeo.preprocesado_reversible_no_salva
