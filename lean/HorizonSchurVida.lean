import MeasuredBlock
import SafeRound
import ReversibleAffineXor
import WormholeBlackHole

/-!
# HorizonSchurVida — horizonte de dimensión finita, Schur y regla prudente

Une los cuatro módulos verificados de `material/`:
* (a) `MeasuredBlock.capacity` / `radixStep` / `radixInverse`: cota de diario + ficha.
* (b) `ReversibleAffineXor`: scrambling discreto reversible de 0 ancillas (`a = 73, c = 36`)
      frente a la pérdida de pureza al trazar un lado del TFD (`WormholeBH`).
* (c) `WormholeBH.schur_det_le_product` extendido a N modos gaussianos independientes.
* (d) `Vida.SafeRound`: abstención prudente ante una banda compatible con dos perfiles.

Límite explícito: son implicaciones matemáticas exactas sobre modelos discretos / enteros.
No prueban nada sobre agujeros negros reales.
-/

namespace HorizonSchurVida

open MeasuredBlock

/-! ## (a) Diario lanzado tras un horizonte finito -/

/-- (a1) Si el canal accesible tiene `M < N` salidas, no hay recuperación inyectiva
    de los `N` estados del diario (palomar `MeasuredBlock.capacity`). -/
theorem diary_no_injective_recovery (N M : Nat) (h : M < N) :
    ¬ ∃ f : Nat → Nat, (∀ i, i < N → f i < M) ∧
      (∀ i j, i < N → j < N → f i = f j → i = j) := by
  rintro ⟨f, hb, hi⟩
  have := capacity N M f hb hi
  omega

/-- (a2) Cota inferior de la ficha: si la salida observable `obs < M` más una ficha
    `tok < 2^k` distinguen los `N` estados, entonces `N ≤ 2^k * M`
    (`radixStep` empaqueta el par, `capacity` cuenta). -/
theorem diary_token_lower_bound (N M k : Nat) (obs tok : Nat → Nat)
    (hobs : ∀ i, i < N → obs i < M) (htok : ∀ i, i < N → tok i < 2 ^ k)
    (inj : ∀ i j, i < N → j < N → obs i = obs j → tok i = tok j → i = j) :
    N ≤ 2 ^ k * M := by
  apply capacity N (2 ^ k * M) (fun i => obs i + M * tok i)
  · intro i hi
    exact (radixStep (htok i hi) (hobs i hi)).1
  · intro i j hi hj heq
    have a := radixStep (htok i hi) (hobs i hi)
    have b := radixStep (htok j hj) (hobs j hj)
    have e : obs i + M * tok i = obs j + M * tok j := heq
    apply inj i j hi hj
    · have h1 : (obs i + M * tok i) % M = (obs j + M * tok j) % M := by rw [e]
      rw [a.2.2, b.2.2] at h1
      exact h1
    · have h1 : (obs i + M * tok i) / M = (obs j + M * tok j) / M := by rw [e]
      rw [a.2.1, b.2.1] at h1
      exact h1

/-- (a3) Suficiencia: si `N ≤ 2^k * M` (y `M > 0`) basta una ficha de `k` bits; la
    reconstrucción es exacta (`radixInverse`). -/
theorem diary_token_sufficient (N M k : Nat) (hM : 0 < M) (h : N ≤ 2 ^ k * M) :
    ∃ obs tok : Nat → Nat, (∀ i, i < N → obs i < M) ∧ (∀ i, i < N → tok i < 2 ^ k) ∧
      (∀ i, i < N → obs i + M * tok i = i) := by
  refine ⟨fun i => i % M, fun i => i / M, ?_, ?_, ?_⟩
  · intro i hi
    exact (radixInverse hM (show i < 2 ^ k * M by omega)).2.1
  · intro i hi
    exact (radixInverse hM (show i < 2 ^ k * M by omega)).1
  · intro i hi
    exact (radixInverse hM (show i < 2 ^ k * M by omega)).2.2

/-- (a4) Bits mínimos de ficha en dos casos concretos:
    `N=5, M=4 → k=1` y `N=2^10, M=2^7 → k=3`. -/
theorem diary_token_examples :
    (∀ k, 5 ≤ 2 ^ k * 4 → 1 ≤ k) ∧ 5 ≤ 2 ^ 1 * 4 ∧
    (∀ k, 1024 ≤ 2 ^ k * 128 → 3 ≤ k) ∧ 1024 ≤ 2 ^ 3 * 128 := by
  refine ⟨?_, by decide, ?_, by decide⟩
  · intro k hk
    rcases k with _ | k
    · simp at hk
    · omega
  · intro k hk
    rcases k with _ | _ | _ | k
    · simp at hk
    · simp at hk
    · simp at hk
    · omega

/-- (a5) Combinación: cualquier protocolo (salida, ficha) inyectivo para `N=5`, `M=4`
    necesita al menos 1 bit de ficha. -/
theorem diary_five_needs_one_bit (k : Nat) (obs tok : Nat → Nat)
    (hobs : ∀ i, i < 5 → obs i < 4) (htok : ∀ i, i < 5 → tok i < 2 ^ k)
    (inj : ∀ i j, i < 5 → j < 5 → obs i = obs j → tok i = tok j → i = j) : 1 ≤ k :=
  diary_token_examples.1 k (diary_token_lower_bound 5 4 k obs tok hobs htok inj)

/-- (a6) Bloque medido como lectura de horizonte: sin índice no hay inversa
    (`impossibleWithoutIndex`); con un índice de 1 bit (`i < 2`) la reconstrucción
    es exacta (`exactC` con `m = 1`). -/
theorem block_readout_needs_one_bit :
    (¬ ∃ f : (Int × Int × Int) → Int × Int × Int × Int,
        ∀ a b c d, valid 1 a b c d → f (measure a b c d) = (a, b, c, d)) ∧
    (∀ a b c d, valid 1 a b c d →
      let l := lower 1 (a+b+c+d) (a+b) (a+c)
      0 ≤ a - l ∧ a - l < 2 ∧ restore (a+b+c+d) (a+b) (a+c) (l + (a - l)) = (a, b, c, d)) := by
  refine ⟨impossibleWithoutIndex, ?_⟩
  intro a b c d ok
  have h := exactC 1 a b c d ok
  dsimp only at h ⊢
  have hu : upper 1 (a+b+c+d) (a+b) (a+c) ≤ 1 := by unfold upper; omega
  have hl : 0 ≤ lower 1 (a+b+c+d) (a+b) (a+c) := by unfold lower; omega
  exact ⟨h.1, by omega, h.2.2⟩

/-! ## (b) Scrambling discreto reversible sin ancillas -/

open ReversibleAffineXor

/-- (b1) `F k 73 36` (familia `a = 2c+1`, `c = 36`) es biyección exacta sobre `[0, 2^k)`
    con inversa explícita: evolución discreta reversible de 0 ancillas. -/
theorem scrambler_73_36_bijective {k : Nat} (hk : 1 ≤ k) :
    (∀ h, h < 2 ^ k → F k 73 36 h < 2 ^ k) ∧
    (∀ h1 h2, h1 < 2 ^ k → h2 < 2 ^ k → F k 73 36 h1 = F k 73 36 h2 → h1 = h2) ∧
    (∀ y, y < 2 ^ k → ∃ h, h < 2 ^ k ∧ F k 73 36 h = y) ∧
    (∀ h, h < 2 ^ k → deshacerFFamilia k 36 (F k 73 36 h) = h) := by
  have e : (73 : Nat) = 2 * 36 + 1 := rfl
  rw [e]
  exact ⟨fun _ hh => F_lt hh,
    fun _ _ h1 h2 heq => F_familia_inyectiva hk h1 h2 heq,
    fun y hy => ⟨deshacerFFamilia k 36 y, deshacerFFamilia_lt hk, F_familia_deshacer hk hy⟩,
    fun _ hh => deshacerFFamilia_F hk hh⟩

/-- (b2) Cardinalidad exacta conservada: cualquier lectura `g` del registro mezclado que
    distinga sus `2^k` valores necesita `≥ 2^k` salidas (inyectividad de `F` +
    `capacity`). El scrambling no comprime ni pierde información global. -/
theorem scrambler_incompressible {k : Nat} (hk : 1 ≤ k) (M : Nat) (g : Nat → Nat)
    (hg : ∀ y, y < 2 ^ k → g y < M)
    (ginj : ∀ y1 y2, y1 < 2 ^ k → y2 < 2 ^ k → g y1 = g y2 → y1 = y2) :
    2 ^ k ≤ M := by
  have hb := scrambler_73_36_bijective hk
  apply capacity (2 ^ k) M (fun h => g (F k 73 36 h))
  · intro i hi
    exact hg _ (hb.1 i hi)
  · intro i j hi hj heq
    exact hb.2.1 i j hi hj (ginj _ _ (hb.1 i hi) (hb.1 j hj) heq)

/-- (b3) Contraste: la evolución global reversible conserva toda la información
    (inversa exacta), mientras que trazar un lado del TFD (`a,b ≠ 0`) da pureza reducida
    estrictamente menor que la global `Z²`. -/
theorem scrambler_vs_trace_purity {k : Nat} (hk : 1 ≤ k) (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ h, h < 2 ^ k → deshacerFFamilia k 36 (F k 73 36 h) = h) ∧
    (WormholeBH.qsum (fun l1 => WormholeBH.qsum (fun r1 => WormholeBH.qsum (fun l2 =>
      WormholeBH.qsum (fun r2 => WormholeBH.CInt.mul (WormholeBH.tfdRho a b l1 r1 l2 r2)
        (WormholeBH.tfdRho a b l2 r2 l1 r1)))))).re = (a * a + b * b) * (a * a + b * b) ∧
    (WormholeBH.trL (WormholeBH.tfdRho a b) false false).re *
      (WormholeBH.trL (WormholeBH.tfdRho a b) false false).re +
    (WormholeBH.trL (WormholeBH.tfdRho a b) true true).re *
      (WormholeBH.trL (WormholeBH.tfdRho a b) true true).re <
    (a * a + b * b) * (a * a + b * b) :=
  ⟨(scrambler_73_36_bijective hk).2.2.2,
   WormholeBH.tfd_global_purity_eq_Z_sq a b,
   WormholeBH.tfd_reduced_purity_strictly_mixed a b ha hb⟩

/-! ## (c) Schur gaussiano para N modos independientes (bloques diagonales 2×2) -/

/-- Modo `(a, b, c)` ↔ covarianza `[[a, b], [b, c]]`. -/
abbrev Mode := Int × Int × Int

/-- Varianza condicional escalada (determinante / complemento de Schur por `a`). -/
def schurM (m : Mode) : Int := m.1 * m.2.2 - m.2.1 * m.2.1
/-- Producto de diagonales (sin acoplamiento). -/
def diagM (m : Mode) : Int := m.1 * m.2.2

/-- Determinante de la covarianza diagonal por bloques. -/
def detSchur : List Mode → Int
  | [] => 1
  | m :: ms => schurM m * detSchur ms

def detDiag : List Mode → Int
  | [] => 1
  | m :: ms => diagM m * detDiag ms

theorem mode_le (m : Mode) : schurM m ≤ diagM m :=
  (WormholeBH.schur_det_le_product m.1 m.2.1 m.2.2).1

theorem mode_eq_iff (m : Mode) : schurM m = diagM m ↔ m.2.1 = 0 :=
  (WormholeBH.schur_det_le_product m.1 m.2.1 m.2.2).2

theorem detSchur_pos (ms : List Mode) (hpd : ∀ m ∈ ms, 0 < schurM m) : 0 < detSchur ms := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    simp only [detSchur]
    exact Int.mul_pos (hpd m (by simp)) (ih (fun x hx => hpd x (by simp [hx])))

/-- (c1) `det Σ ≤ ∏ a_i c_i` para N modos definidos positivos. -/
theorem gaussian_modes_schur_le (ms : List Mode) (hpd : ∀ m ∈ ms, 0 < schurM m) :
    detSchur ms ≤ detDiag ms := by
  induction ms with
  | nil => exact Int.le_refl _
  | cons m ms ih =>
    simp only [detSchur, detDiag]
    have hS := detSchur_pos ms (fun x hx => hpd x (by simp [hx]))
    have hT := ih (fun x hx => hpd x (by simp [hx]))
    have hs := hpd m (by simp)
    have hm := mode_le m
    have e1 : schurM m * detSchur ms ≤ diagM m * detSchur ms :=
      Int.mul_le_mul_of_nonneg_right hm (Int.le_of_lt hS)
    have e2 : diagM m * detSchur ms ≤ diagM m * detDiag ms :=
      Int.mul_le_mul_of_nonneg_left hT (by omega)
    exact Int.le_trans e1 e2

/-- (c2) Igualdad si todos los acoplamientos son nulos. -/
theorem gaussian_modes_eq_of_uncoupled (ms : List Mode) (h0 : ∀ m ∈ ms, m.2.1 = 0) :
    detSchur ms = detDiag ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [detSchur, detDiag]
    rw [(mode_eq_iff m).2 (h0 m (by simp)), ih (fun x hx => h0 x (by simp [hx]))]

/-- (c3) Reducción estricta de la varianza condicional ↔ algún acoplamiento `b_i ≠ 0`. -/
theorem gaussian_modes_strict_iff (ms : List Mode) (hpd : ∀ m ∈ ms, 0 < schurM m) :
    detSchur ms < detDiag ms ↔ ∃ m ∈ ms, m.2.1 ≠ 0 := by
  constructor
  · intro hlt
    apply Classical.byContradiction
    intro hno
    have h0 : ∀ m ∈ ms, m.2.1 = 0 := by
      intro m hm
      apply Classical.byContradiction
      intro hne
      exact hno ⟨m, hm, hne⟩
    rw [gaussian_modes_eq_of_uncoupled ms h0] at hlt
    exact Int.lt_irrefl _ hlt
  · intro ⟨w, hw, hb⟩
    induction ms with
    | nil => simp at hw
    | cons m ms ih =>
      simp only [detSchur, detDiag]
      have hS := detSchur_pos ms (fun x hx => hpd x (by simp [hx]))
      have hT := gaussian_modes_schur_le ms (fun x hx => hpd x (by simp [hx]))
      have hs := hpd m (by simp)
      have hm := mode_le m
      rcases List.mem_cons.mp hw with rfl | hw'
      · have hlt : schurM w < diagM w := by
          have hne : schurM w ≠ diagM w := fun e => hb ((mode_eq_iff w).1 e)
          omega
        have e1 : schurM w * detSchur ms < diagM w * detSchur ms :=
          Int.mul_lt_mul_of_pos_right hlt hS
        have e2 : diagM w * detSchur ms ≤ diagM w * detDiag ms :=
          Int.mul_le_mul_of_nonneg_left hT (by omega)
        exact Int.lt_of_lt_of_le e1 e2
      · have hlt := ih (fun x hx => hpd x (by simp [hx])) hw'
        have e1 : schurM m * detSchur ms < schurM m * detDiag ms :=
          Int.mul_lt_mul_of_pos_left hlt hs
        have e2 : schurM m * detDiag ms ≤ diagM m * detDiag ms :=
          Int.mul_le_mul_of_nonneg_right hm (by omega)
        exact Int.lt_of_lt_of_le e1 e2

/-- (c4) Ejemplo: 3 modos, solo el segundo acoplado → reducción estricta (6 < 30). -/
theorem gaussian_three_modes_example :
    detSchur [(2, 0, 3), (5, 2, 1), (1, 0, 1)] = 6 ∧
    detDiag [(2, 0, 3), (5, 2, 1), (1, 0, 1)] = 30 := by decide

/-! ## (d) Inferencia prudente ante ambigüedad local / otro lado -/

open Vida.SafeRound

/-- (d1) Si la propuesta `p` es el redondeo entero del punto medio de dos verdades
    compatibles de la banda (perfil local `v`, perfil con aporte del otro lado `w`),
    ninguna corrección `q` dentro de la caja mejora a la vez todas las verdades:
    siempre existe una verdad de la banda en la que `q` no reduce la pérdida.
    Abstenerse (`q = p`) tiene cambio exactamente 0. (Usa `twins` con `k = 0`.) -/
theorem prudent_no_universal_improvement {m l u : Int} {p v w : V}
    (hp : box m p) (av : band m l u v) (aw : band m l u w)
    (tv : total v = l) (tw : total w = l)
    (middle : ∀ i, -1 ≤ 2 * p i - v i - w i ∧ 2 * p i - v i - w i ≤ 1) :
    (∀ q, box m q → ∃ x, band m l u x ∧ 0 ≤ change p q x) ∧
    (∀ q, box m q → ¬ ∀ x, band m l u x → change p q x < 0) ∧
    (∀ x, change p p x = 0) := by
  have hc : capped m 0 p p := fun i => Or.inl (Int.sub_self _)
  have hbst := twins hc (Int.le_refl 0) hp v w av aw
    ⟨tv, fun i => Or.inl (Int.sub_self _)⟩ ⟨tw, fun i => Or.inl (Int.sub_self _)⟩ middle
  have f0 : floorCost 0 l p p = 0 := by
    simp [floorCost, loss, total]
  rw [f0] at hbst
  have part1 : ∀ q, box m q → ∃ x, band m l u x ∧ 0 ≤ change p q x :=
    fun q hq => hbst.2.2 q hq
  refine ⟨part1, ?_, ?_⟩
  · intro q hq hall
    obtain ⟨x, hx, h0⟩ := part1 q hq
    have := hall x hx
    omega
  · intro x
    simp [change]

/-- (d2) Regla de abstención: con el ganador `b` de `twins` dentro de la banda, existe
    una corrección que no empeora ninguna verdad compatible ↔ `floorCost k l p b ≤ 0`
    (composición `twins` → `restrict` → `safe_iff`). -/
theorem prudent_abstain_iff {m k l u : Int} {p b v w : V}
    (hc : capped m k p b) (hk : 0 ≤ k) (hb : box m b)
    (av : band m l u v) (aw : band m l u w)
    (tv : tight m k l p b v) (tw : tight m k l p b w)
    (middle : ∀ i, -1 ≤ 2 * b i - v i - w i ∧ 2 * b i - v i - w i ≤ 1)
    (hbb : band m l u b) :
    (∃ q, band m l u q ∧ ∀ x, band m l u x → change p q x ≤ 0) ↔ floorCost k l p b ≤ 0 :=
  safe_iff (restrict (twins hc hk hb v w av aw tv tw middle) hbb)

/-- Perfiles concretos de 4 observables (escala `m = 10`, banda de suma `[8, 10]`). -/
def pObs : V := fun i => [3, 3, 1, 1].getD i.val 0
def vLocal : V := fun i => [2, 2, 2, 2].getD i.val 0
def wOther : V := fun i => [4, 4, 0, 0].getD i.val 0

theorem fin4_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i, P i := by
  intro ⟨i, hi⟩
  rcases i with _ | _ | _ | _ | i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · omega

/-- (d3) Instancia astrofísica: la propuesta `(3,3,1,1)` es compatible con el perfil local
    `(2,2,2,2)` y con el perfil con aporte del otro lado `(4,4,0,0)`; ninguna corrección
    en la caja mejora todas las verdades de la banda, y forzar el perfil local empeora
    estrictamente la pérdida (de 4 a 16) si la verdad es la del otro lado. -/
theorem astro_ambiguity_instance :
    band 10 8 10 vLocal ∧ band 10 8 10 wOther ∧ band 10 8 10 pObs ∧
    (∀ q, box 10 q → ¬ ∀ x, band 10 8 10 x → change pObs q x < 0) ∧
    change pObs vLocal wOther = 12 := by
  have bp : box 10 pObs := fin4_cases _ (by decide) (by decide) (by decide) (by decide)
  have bv : box 10 vLocal := fin4_cases _ (by decide) (by decide) (by decide) (by decide)
  have bw : box 10 wOther := fin4_cases _ (by decide) (by decide) (by decide) (by decide)
  have av : band 10 8 10 vLocal := ⟨bv, by decide, by decide⟩
  have aw : band 10 8 10 wOther := ⟨bw, by decide, by decide⟩
  have ap : band 10 8 10 pObs := ⟨bp, by decide, by decide⟩
  have mid : ∀ i, -1 ≤ 2 * pObs i - vLocal i - wOther i ∧ 2 * pObs i - vLocal i - wOther i ≤ 1 :=
    fin4_cases _ (by decide) (by decide) (by decide) (by decide)
  have h := prudent_no_universal_improvement bp av aw (by decide) (by decide) mid
  exact ⟨av, aw, ap, h.2.1, by decide⟩

/-! ## Enlace: no-señalización desde el otro lado -/

/-- (e1) Ninguna unitaria local en el otro lado (L) cambia el estado reducido del
    observador (R), salvo el factor de escala: el diario no se lee sin canal clásico. -/
theorem other_side_no_signaling (U : WormholeBH.QMat1) (ρ : WormholeBH.QMat2) (s : Int)
    (hU : WormholeBH.isScaledUnitL U s) :
    ∀ r1 r2 : Bool, WormholeBH.trL (WormholeBH.applyLocalL U ρ) r1 r2 =
      WormholeBH.CInt.mul (WormholeBH.CInt.ofInt s) (WormholeBH.trL ρ r1 r2) :=
  WormholeBH.quantum_no_signaling_unitary U ρ s hU

end HorizonSchurVida

#print axioms HorizonSchurVida.diary_no_injective_recovery
#print axioms HorizonSchurVida.diary_token_lower_bound
#print axioms HorizonSchurVida.diary_token_sufficient
#print axioms HorizonSchurVida.diary_token_examples
#print axioms HorizonSchurVida.diary_five_needs_one_bit
#print axioms HorizonSchurVida.block_readout_needs_one_bit
#print axioms HorizonSchurVida.scrambler_73_36_bijective
#print axioms HorizonSchurVida.scrambler_incompressible
#print axioms HorizonSchurVida.scrambler_vs_trace_purity
#print axioms HorizonSchurVida.mode_le
#print axioms HorizonSchurVida.mode_eq_iff
#print axioms HorizonSchurVida.detSchur_pos
#print axioms HorizonSchurVida.gaussian_modes_schur_le
#print axioms HorizonSchurVida.gaussian_modes_eq_of_uncoupled
#print axioms HorizonSchurVida.gaussian_modes_strict_iff
#print axioms HorizonSchurVida.gaussian_three_modes_example
#print axioms HorizonSchurVida.prudent_no_universal_improvement
#print axioms HorizonSchurVida.prudent_abstain_iff
#print axioms HorizonSchurVida.fin4_cases
#print axioms HorizonSchurVida.astro_ambiguity_instance
#print axioms HorizonSchurVida.other_side_no_signaling
