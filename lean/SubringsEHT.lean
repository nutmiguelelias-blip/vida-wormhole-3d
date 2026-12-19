import Bases
import WormholeBlackHole

/-!
# Subanillos fotónicos y observables interferométricos (Lean 4.36.0, solo núcleo)

Aritmética entera exacta (`Int`). Cuatro bloques:
a) Jerarquía geométrica de anchuras de subanillos `w_n` (razón `p/q < 1`).
b) Relleno del nulo interferométrico por flujo central (`eta > 0`) y ruptura de `Gemelos`.
c) Invariancia exacta de la fase de cierre ante errores por estación.
d) Antisimetría de la fase de cierre bajo rotación de 180° (conjugación de Fourier):
   las amplitudes forman `Gemelos`, el bispectro (fase de cierre) los separa.

Límite: son implicaciones condicionales sobre modelos escalados a enteros; no prueban
nada sobre M87* por sí solas.
-/

namespace SubringsEHT

open WormholeBH (CInt)

-- ===========================================================================
-- a) Jerarquía geométrica de subanillos
-- ===========================================================================

/-- a1. Si `q·w₁ ≤ p·w₀`, `0 < p < q` y `w₁ > 0`, el subanillo siguiente es estrictamente
más estrecho: `w₁ < w₀`. -/
theorem subanillo_mas_estrecho (p q w0 w1 : Int) (hp : 0 < p) (hpq : p < q)
    (hw1 : 0 < w1) (h : q * w1 ≤ p * w0) : w1 < w0 := by
  -- p·w₁ < q·w₁ ≤ p·w₀  ⇒  p·w₁ < p·w₀  ⇒  w₁ < w₀
  have h1 : p * w1 < q * w1 := Int.mul_lt_mul_of_pos_right hpq hw1
  have h2 : p * w1 < p * w0 := Int.lt_of_lt_of_le h1 h
  exact Int.lt_of_mul_lt_mul_left h2 (Int.le_of_lt hp)

/-- a2. Dos pasos de la escalera: `q²·w₂ ≤ p²·w₀`. -/
theorem subanillo_dos_pasos (p q w0 w1 w2 : Int) (hp : 0 < p) (hpq : p < q)
    (h01 : q * w1 ≤ p * w0) (h12 : q * w2 ≤ p * w1) :
    q * q * w2 ≤ p * p * w0 := by
  have hq : 0 ≤ q := Int.le_of_lt (Int.lt_trans hp hpq)
  have hp' : 0 ≤ p := Int.le_of_lt hp
  -- q·(q·w₂) ≤ q·(p·w₁) = p·(q·w₁) ≤ p·(p·w₀)
  have s1 : q * (q * w2) ≤ q * (p * w1) := Int.mul_le_mul_of_nonneg_left h12 hq
  have s2 : p * (q * w1) ≤ p * (p * w0) := Int.mul_le_mul_of_nonneg_left h01 hp'
  have e1 : q * (p * w1) = p * (q * w1) := by
    rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm q p]
  rw [Int.mul_assoc q q w2, Int.mul_assoc p p w0]
  exact Int.le_trans s1 (e1 ▸ s2)

/-- Suma parcial `S_N = w₀ + … + w_N`. -/
def sumaParcial (w : Nat → Int) : Nat → Int
  | 0 => w 0
  | n + 1 => sumaParcial w n + w (n + 1)

/-- a3. Identidad telescópica acotada: `(q-p)·S_N + p·w_N ≤ q·w₀`. -/
theorem suma_parcial_telescopica (p q : Int) (w : Nat → Int)
    (h : ∀ n, q * w (n + 1) ≤ p * w n) :
    ∀ N, (q - p) * sumaParcial w N + p * w N ≤ q * w 0 := by
  intro N
  induction N with
  | zero =>
    simp only [sumaParcial]
    rw [Int.sub_mul]; omega
  | succ n ih =>
    simp only [sumaParcial]
    have hn := h n
    rw [Int.mul_add]
    -- (q-p)·w_{n+1} + p·w_{n+1} = q·w_{n+1}
    have e : (q - p) * w (n + 1) + p * w (n + 1) = q * w (n + 1) := by
      rw [Int.sub_mul]; omega
    omega

/-- a4. Cota uniforme de la suma parcial: con anchuras positivas, `(q-p)·S_N < q·w₀`
para todo `N` (la serie de subanillos converge, `S_N < q·w₀/(q-p)`). -/
theorem suma_parcial_acotada (p q : Int) (w : Nat → Int) (hp : 0 < p)
    (hpos : ∀ n, 0 < w n) (h : ∀ n, q * w (n + 1) ≤ p * w n) (N : Nat) :
    (q - p) * sumaParcial w N < q * w 0 := by
  have t := suma_parcial_telescopica p q w h N
  have hpw : 0 < p * w N := Int.mul_pos hp (hpos N)
  omega

/-- a5. Toda la escalera es estrictamente decreciente. -/
theorem escalera_decreciente (p q : Int) (w : Nat → Int) (hp : 0 < p) (hpq : p < q)
    (hpos : ∀ n, 0 < w n) (h : ∀ n, q * w (n + 1) ≤ p * w n) (n : Nat) :
    w (n + 1) < w n :=
  subanillo_mas_estrecho p q (w n) (w (n + 1)) hp hpq (hpos (n + 1)) (h n)

-- ===========================================================================
-- b) Relleno del mínimo interferométrico por flujo central
-- ===========================================================================

/-- Visibilidad escalada en el primer nulo `u₀`: con `eta = e/D`,
`D·V(eta) = (D - e)·V_ring + e·V_core`. -/
def visNulo (D Vr Vc e : Int) : Int := (D - e) * Vr + e * Vc

theorem visNulo_resta (D Vr Vc e : Int) :
    visNulo D Vr Vc e - visNulo D Vr Vc 0 = e * (Vc - Vr) := by
  unfold visNulo
  rw [Int.sub_mul, Int.mul_sub]
  simp only [Int.sub_zero, Int.zero_mul, Int.add_zero]
  omega

/-- b1. Si `V_ring < V_core` (en particular `V_ring = 0` o `|V_ring| < V_core`) y `e > 0`,
la visibilidad en el nulo sube estrictamente. -/
theorem relleno_eleva_minimo (D Vr Vc e : Int) (hVr : Vr < Vc) (he : 0 < e) :
    visNulo D Vr Vc 0 < visNulo D Vr Vc e := by
  have h := visNulo_resta D Vr Vc e
  have hpos : 0 < e * (Vc - Vr) := Int.mul_pos he (by omega)
  omega

/-- b2. Caso del nulo exacto (`V_ring = 0`, `V_core > 0`): `V(0) = 0 < V(eta)`. -/
theorem relleno_nulo_exacto (D Vc e : Int) (hVc : 0 < Vc) (he : 0 < e) :
    visNulo D 0 Vc 0 = 0 ∧ 0 < visNulo D 0 Vc e := by
  constructor
  · simp [visNulo]
  · have := relleno_eleva_minimo D 0 Vc e hVc he
    simpa [visNulo] using this

/-- b3. Hipótesis del encargo `V_ring = 0 ∨ |V_ring| < V_core` con `V_core > 0`. -/
theorem relleno_hipotesis_encargo (D Vr Vc e : Int) (hVc : 0 < Vc)
    (hcaso : Vr = 0 ∨ (Vr < Vc ∧ -Vc < Vr)) (he : 0 < e) :
    visNulo D Vr Vc 0 < visNulo D Vr Vc e := by
  apply relleno_eleva_minimo D Vr Vc e _ he
  rcases hcaso with h0 | ⟨h1, _⟩
  · omega
  · exact h1

/-- b4. El nulo distingue `eta = 0` de `eta > 0`: no son `Gemelos`. -/
theorem nulo_rompe_gemelos (D Vr Vc e : Int) (hVr : Vr < Vc) (he : 0 < e) :
    ¬ Gemelos (visNulo D Vr Vc) 0 e := by
  intro ⟨_, hig⟩
  have := relleno_eleva_minimo D Vr Vc e hVr he
  omega

/-- b5. Más fuerte: la visibilidad en el nulo es inyectiva en `e`, así que existe una
lectura que recupera `eta` exactamente (en sus valores alcanzados). -/
theorem nulo_inyectivo (D Vr Vc : Int) (hVr : Vr < Vc) (e1 e2 : Int)
    (h : visNulo D Vr Vc e1 = visNulo D Vr Vc e2) : e1 = e2 := by
  have a := visNulo_resta D Vr Vc e1
  have b := visNulo_resta D Vr Vc e2
  have hm : e1 * (Vc - Vr) = e2 * (Vc - Vr) := by omega
  exact Int.eq_of_mul_eq_mul_right (by omega) hm

/-- b6. Contraste: el flujo total (línea base cero, `V_ring(0) = V_core(0) = F`) NO
distingue `eta`: `0` y `e ≠ 0` son `Gemelos`, y ninguna lectura deshace ese observable. -/
theorem flujo_total_gemelos (D F e : Int) (he : e ≠ 0) :
    Gemelos (visNulo D F F) 0 e ∧ ¬ ∃ R : Int → Int, Deshace (visNulo D F F) R := by
  have hg : Gemelos (visNulo D F F) 0 e := by
    refine ⟨fun h => he h.symm, ?_⟩
    have := visNulo_resta D F F e
    simp only [Int.sub_self, Int.mul_zero] at this
    omega
  exact ⟨hg, gemelos_impiden_deshacer _ 0 e hg⟩

-- ===========================================================================
-- c) Invariancia exacta de la fase de cierre
-- ===========================================================================

/-- Fase de cierre orientada de un triángulo `i → j → k → i`. -/
def faseCierre (fij fjk fki : Int) : Int := fij + fjk + fki

/-- c1. Errores instrumentales arbitrarios por estación se cancelan idénticamente. -/
theorem cierre_invariante (fij fjk fki ei ej ek : Int) :
    faseCierre (fij + ei - ej) (fjk + ej - ek) (fki + ek - ei) = faseCierre fij fjk fki := by
  unfold faseCierre; omega

/-- c2. Versión con la suma explícita del encargo. -/
theorem cierre_cancela_estaciones (fij fjk fki ei ej ek : Int) :
    (fij + ei - ej) + (fjk + ej - ek) + (fki + ek - ei) = fij + fjk + fki := by
  omega

/-- c3. Como observable, la fase de cierre corrompida es la misma función de las fases
verdaderas para cualquier error: los errores son `Gemelos` (invisibles) para ella. -/
theorem errores_invisibles_al_cierre (fij fjk fki : Int) (e e' : Int × Int × Int)
    (hne : e ≠ e') :
    Gemelos (fun x : Int × Int × Int =>
      faseCierre (fij + x.1 - x.2.1) (fjk + x.2.1 - x.2.2) (fki + x.2.2 - x.1)) e e' := by
  refine ⟨hne, ?_⟩
  simp only [cierre_invariante]

-- ===========================================================================
-- d) Rotación de 180°: conjugación de Fourier
-- ===========================================================================

/-- c4/d1. Invertir el signo de todas las fases invierte exactamente la fase de cierre. -/
theorem cierre_antisimetrico (fij fjk fki : Int) :
    faseCierre (-fij) (-fjk) (-fki) = - faseCierre fij fjk fki := by
  unfold faseCierre; omega

/-- d2. Si la fase de cierre es no nula, la imagen girada 180° tiene otra fase de cierre. -/
theorem cierre_distingue_giro (fij fjk fki : Int) (h : faseCierre fij fjk fki ≠ 0) :
    faseCierre (-fij) (-fjk) (-fki) ≠ faseCierre fij fjk fki := by
  rw [cierre_antisimetrico]; omega

/-- Amplitud al cuadrado `|V|²` de una visibilidad compleja entera. -/
def amp2 (z : CInt) : Int := z.re * z.re + z.im * z.im

/-- Datos de un triángulo: tres visibilidades complejas. -/
abbrev Tri := CInt × CInt × CInt

/-- Rotación de 180° del cielo: `V(u) ↦ V(-u) = conj V(u)` para imagen real. -/
def girar (t : Tri) : Tri := (CInt.conj t.1, CInt.conj t.2.1, CInt.conj t.2.2)

/-- Observable "solo amplitudes". -/
def amplitudes (t : Tri) : Int × Int × Int := (amp2 t.1, amp2 t.2.1, amp2 t.2.2)

/-- Bispectro `B = V_ij·V_jk·V_ki` (su argumento es la fase de cierre). -/
def bispectro (t : Tri) : CInt := CInt.mul (CInt.mul t.1 t.2.1) t.2.2

/-- d3. Las amplitudes son idénticas tras el giro. -/
theorem amplitudes_invariantes_giro (t : Tri) : amplitudes (girar t) = amplitudes t := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := t
  simp only [amplitudes, girar, amp2, CInt.conj]
  simp only [Int.neg_mul_neg]

/-- d4. El bispectro de la imagen girada es el conjugado del original. -/
theorem bispectro_giro (t : Tri) : bispectro (girar t) = CInt.conj (bispectro t) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩⟩ := t
  simp only [bispectro, girar, CInt.mul, CInt.conj, CInt.mk.injEq]
  -- expandimos todos los productos y comparamos monomios (átomos para omega)
  simp only [Int.add_mul, Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
    Int.mul_assoc]
  constructor <;> omega

/-- d5. Solo amplitudes: una imagen con alguna visibilidad no real y su girada son
`Gemelos`; por tanto ninguna lectura de amplitudes recupera la imagen. -/
theorem solo_amplitudes_gemelos (t : Tri) (hne : girar t ≠ t) :
    Gemelos amplitudes t (girar t) ∧ ¬ ∃ R, Deshace amplitudes R :=
  have hg : Gemelos amplitudes t (girar t) :=
    ⟨fun h => hne h.symm, (amplitudes_invariantes_giro t).symm⟩
  ⟨hg, gemelos_impiden_deshacer _ _ _ hg⟩

/-- d6. Con fase de cierre no trivial (`Im B ≠ 0`), el bispectro separa la imagen de su
girada: ya no son `Gemelos`. -/
theorem bispectro_rompe_gemelos (t : Tri) (hB : (bispectro t).im ≠ 0) :
    ¬ Gemelos bispectro t (girar t) := by
  intro ⟨_, h⟩
  rw [bispectro_giro] at h
  have him := congrArg CInt.im h
  simp only [CInt.conj] at him
  omega

/-- d7. Testigo explícito: triángulo concreto con `Im B ≠ 0`, amplitudes gemelas
y bispectros distintos. -/
theorem testigo_giro :
    let t : Tri := (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩)
    girar t ≠ t ∧ amplitudes (girar t) = amplitudes t ∧ bispectro (girar t) ≠ bispectro t := by
  decide

end SubringsEHT

#print axioms SubringsEHT.subanillo_mas_estrecho
#print axioms SubringsEHT.subanillo_dos_pasos
#print axioms SubringsEHT.suma_parcial_telescopica
#print axioms SubringsEHT.suma_parcial_acotada
#print axioms SubringsEHT.escalera_decreciente
#print axioms SubringsEHT.visNulo_resta
#print axioms SubringsEHT.relleno_eleva_minimo
#print axioms SubringsEHT.relleno_nulo_exacto
#print axioms SubringsEHT.relleno_hipotesis_encargo
#print axioms SubringsEHT.nulo_rompe_gemelos
#print axioms SubringsEHT.nulo_inyectivo
#print axioms SubringsEHT.flujo_total_gemelos
#print axioms SubringsEHT.cierre_invariante
#print axioms SubringsEHT.cierre_cancela_estaciones
#print axioms SubringsEHT.errores_invisibles_al_cierre
#print axioms SubringsEHT.cierre_antisimetrico
#print axioms SubringsEHT.cierre_distingue_giro
#print axioms SubringsEHT.amplitudes_invariantes_giro
#print axioms SubringsEHT.bispectro_giro
#print axioms SubringsEHT.solo_amplitudes_gemelos
#print axioms SubringsEHT.bispectro_rompe_gemelos
#print axioms SubringsEHT.testigo_giro
