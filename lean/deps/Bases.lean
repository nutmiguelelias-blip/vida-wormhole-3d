import Std
/- Fragmentos públicos de V.I.D.A. Cotejo de objetos Git en Procedencia.json. -/
-- Stage2 · línea 8
def Deshace {α β : Type} (L : α → β) (R : β → α) : Prop :=
  ∀ x, R (L x) = x

/-- Gemelos: dos entradas distintas a las que `L` da la misma salida. -/
def Gemelos {α β : Type} (L : α → β) (x y : α) : Prop :=
  x ≠ y ∧ L x = L y

/-- T1. Si `L` tiene un par de gemelos, ninguna `R` la deshace. -/
theorem gemelos_impiden_deshacer {α β : Type} (L : α → β) (x y : α)
    (h : Gemelos L x y) : ¬ ∃ R : β → α, Deshace L R := by
  intro ⟨R, hR⟩
  have he : x = y := calc
    x = R (L x) := (hR x).symm
    _ = R (L y) := congrArg R h.2
    _ = y := hR y
  exact h.1 he

/-- T2. Poner un paso reversible antes de `L` y cualquier paso después no quita los gemelos. -/
theorem pasos_reversibles_no_quitan_gemelos {α β γ δ : Type}
    (L : α → β) (antes : δ → α) (antesInv : α → δ) (despues : β → γ)
    (hAntes : ∀ a, antes (antesInv a) = a)
    (x y : α) (h : Gemelos L x y) :
    Gemelos (fun d => despues (L (antes d))) (antesInv x) (antesInv y) := by
  constructor
  · intro he
    apply h.1
    calc
      x = antes (antesInv x) := (hAntes x).symm
      _ = antes (antesInv y) := congrArg antes he
      _ = y := hAntes y
  · dsimp
    rw [hAntes x, hAntes y, h.2]

-- Stage11 · línea 359
theorem flujo_reversible_no_salva_gemelos {α β γ δ : Type}
    (L : α → β) (antes : δ → α) (antesInv : α → δ) (despues : β → γ)
    (hAntes : ∀ a, antes (antesInv a) = a)
    (x y : α) (h : Gemelos L x y) :
    ¬ ∃ R : γ → δ, Deshace (fun d => despues (L (antes d))) R := by
  have hgem := pasos_reversibles_no_quitan_gemelos L antes antesInv despues hAntes x y h
  exact gemelos_impiden_deshacer _ (antesInv x) (antesInv y) hgem

namespace Negativa
-- Stage8 · línea 227
theorem colisiones_irrecuperables {X S : Type} (E : X → S) (x y : X)
    (h : Gemelos E x y) : ¬ ∃ D : S → X, Deshace E D := by
  exact gemelos_impiden_deshacer E x y h

-- Stage8 · línea 232
theorem transformar_no_separa {α β γ δ : Type}
    (L : α → β) (antes : δ → α) (antesInv : α → δ) (despues : β → γ)
    (hAntes : ∀ a, antes (antesInv a) = a)
    (x y : α) (h : Gemelos L x y) :
    Gemelos (fun d => despues (L (antes d))) (antesInv x) (antesInv y) := by
  exact pasos_reversibles_no_quitan_gemelos L antes antesInv despues hAntes x y h

-- Stage8 · línea 211
theorem semilla_fija_unica {S X : Type} (D : S → X) (s : S) (x y : X)
    (hx : D s = x) (hy : D s = y) : x = y := by
  exact hx.symm.trans hy

end Negativa
namespace Dictamen
-- Stage5 · línea 257
theorem una_semilla_no_reconstruye_dos_distintos {S X : Type} (D : S → X)
    (s : S) (x y : X) (hxy : x ≠ y) : ¬ (D s = x ∧ D s = y) := by
  intro ⟨hx, hy⟩
  exact hxy (hx.symm.trans hy)

end Dictamen
namespace MeasuredBlock
-- MeasuredBlock · línea 79
theorem capacity (n m : Nat) (f : Nat → Nat)
    (bounded : ∀ i, i < n → f i < m)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ m := by
  induction n generalizing m f with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => have := bounded n (by omega); omega
    | succ m =>
      let g := fun i => if f i = m then f n else f i
      have distinct : ∀ i, i < n → f i ≠ f n := by
        intro i hi eq
        have := inj i n (by omega) (by omega) eq
        omega
      apply Nat.succ_le_succ
      apply ih m g
      · intro i hi
        have := distinct i hi
        have := bounded i (by omega)
        have := bounded n (by omega)
        dsimp only [g]
        split <;> omega
      · intro i j hi hj eq
        have a := distinct i hi
        have b := distinct j hj
        apply inj i j (by omega) (by omega)
        dsimp only [g] at eq
        split at eq <;> split at eq <;> omega

end MeasuredBlock
-- Indice · línea 8
namespace Vida

def Cuenta {X : Type} (P : X → Prop) (n : Nat) : Prop :=
  ∃ (cod : X → Nat) (leer : Nat → X),
    (∀ x, P x → cod x < n ∧ leer (cod x) = x) ∧
    (∀ i, i < n → P (leer i) ∧ cod (leer i) = i)

def Cabe {X : Type} (P : X → Prop) (k : Nat) : Prop :=
  ∃ (cod : X → Nat) (leer : Nat → X),
    ∀ x, P x → cod x < 2^k ∧ leer (cod x) = x

def Minimo {X : Type} (P : X → Prop) (k : Nat) :=
  Cabe P k ∧ ∀ j, Cabe P j → k ≤ j

def Umbral (n k : Nat) := n ≤ 2^k ∧ (k = 0 ∨ 2^(k-1) < n)

variable {X Y : Type} {P Q : X → Prop} {n m k : Nat}

theorem capacidad (h : Cuenta P n) : Cabe P k ↔ n ≤ 2^k := by
  obtain ⟨r,u,iz,de⟩ := h
  constructor
  · rintro ⟨e,d,ok⟩
    apply MeasuredBlock.capacity n (2^k) (fun i => e (u i))
    · exact fun i hi => (ok _ (de i hi).1).1
    · intro i j hi hj he
      have a := de i hi
      have b := de j hj
      have g := congrArg d he
      change d (e (u i)) = d (e (u j)) at g
      rw [(ok _ a.1).2,(ok _ b.1).2] at g
      exact a.2.symm.trans ((congrArg r g).trans b.2)
  · exact fun hn => ⟨r,u,fun x hx => ⟨Nat.lt_of_lt_of_le (iz x hx).1 hn,(iz x hx).2⟩⟩

theorem minimo (h : Cuenta P n) (v : Umbral n k) : Minimo P k := by
  refine ⟨(capacidad h).mpr v.1, ?_⟩
  intro j hj
  have b := (capacidad h).mp hj
  rcases v.2 with z|p
  · omega
  · apply Nat.le_of_not_lt
    intro a
    exact Nat.not_lt_of_ge (Nat.le_trans b (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show j ≤ k-1 by omega))) p

end Vida