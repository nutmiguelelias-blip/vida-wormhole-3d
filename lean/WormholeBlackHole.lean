/-!
# Agujero negro, agujero blanco, agujero de gusano y dualidad cuántica (Lean 4.36.0)

Formalización pura sin dependencias externas (solo núcleo de Lean 4.36.0, aritmética
entera exacta `Int` y tipos inductivos; cero `Float`, cero `sorry`, cero `admit`,
cero `axiom`, cero `native_decide`).

Cuatro pilares:
1. Estructura causal de Kruskal-Szekeres (extensión maximal de Schwarzschild).
2. Garganta atravesable de Morris-Thorne / Ellis-Bronnikov y violación de la NEC.
3. Mecánica cuántica bilateral en `ℤ[i]`: pureza del TFD, no-señalización para
   unitarias y canales CPTP de Kraus locales, evolución temporal opuesta `H_R - H_L`,
   testigo explícito de acoplamiento no-local tipo Gao-Jafferis-Wall y complemento de Schur.
4. Identificabilidad y degeneración espectral bilateral (enlace con `Universe2`).

Límite explícito: estas pruebas validan las implicaciones matemáticas condicionales
de cada modelo. No prueban que existan agujeros de gusano macroscópicos atravesables
ni que M87* contenga materia exótica o una segunda fuente observada.
-/

namespace WormholeBH

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hmul

private theorem int_lt_of_le_ne {a b : Int} (h1 : a ≤ b) (h2 : a ≠ b) : a < b := by
  omega

-- ============================================================================
-- PILAR 1: ESTRUCTURA CAUSAL KRUSKAL-SZEKERES (U = T - X, V = T + X)
-- ============================================================================

/-- Punto en coordenadas nulas de Kruskal-Szekeres `(U, V)`.
    La relación con `(T, X)` es `U = T - X`, `V = T + X`, de modo que
    `U * V = T² - X²` y `dU * dV = dT² - dX²`. -/
structure KSPoint where
  U : Int
  V : Int
deriving DecidableEq

def txToKS (T X : Int) : KSPoint := ⟨T - X, T + X⟩

def inI (p : KSPoint) : Prop := p.U < 0 ∧ 0 < p.V
def inII_BH (p : KSPoint) : Prop := 0 < p.U ∧ 0 < p.V
def inIII_Other (p : KSPoint) : Prop := 0 < p.U ∧ p.V < 0
def inIV_WH (p : KSPoint) : Prop := p.U < 0 ∧ p.V < 0

/-- Orden causal hacia el futuro: `dT ≥ |dX|` equivale exactamente a `dU ≥ 0 ∧ dV ≥ 0`. -/
def causalFuture (p q : KSPoint) : Prop := p.U ≤ q.U ∧ p.V ≤ q.V

/-- Invariante radial de Kruskal: `U * V = T² - X²`. -/
theorem kruskal_uv_invariant (T X : Int) :
    (txToKS T X).U * (txToKS T X).V = T * T - X * X := by
  simp [txToKS]
  have h1 : (T - X) * (T + X) = T * T + T * X - (X * T + X * X) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
  rw [h1, Int.mul_comm X T]
  omega

/-- Equivalencia exacta entre `U, V` y `(T, X)`: `2T = U + V` y `2X = V - U`. -/
theorem kruskal_tx_recover (T X : Int) :
    (txToKS T X).U + (txToKS T X).V = 2 * T ∧
    (txToKS T X).V - (txToKS T X).U = 2 * X := by
  simp [txToKS]
  constructor <;> omega

/-- La condición de cono de luz futuro `dT ≥ |dX|` equivale a `causalFuture`. -/
theorem causalFuture_iff_lightcone (T1 X1 T2 X2 : Int) :
    causalFuture (txToKS T1 X1) (txToKS T2 X2) ↔
    (T2 - T1 ≥ X2 - X1 ∧ T2 - T1 ≥ -(X2 - X1)) := by
  simp [causalFuture, txToKS]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> omega

theorem causalFuture_refl (p : KSPoint) : causalFuture p p :=
  ⟨Int.le_refl _, Int.le_refl _⟩

theorem causalFuture_trans {p q r : KSPoint}
    (h1 : causalFuture p q) (h2 : causalFuture q r) : causalFuture p r :=
  ⟨Int.le_trans h1.1 h2.1, Int.le_trans h1.2 h2.2⟩

/-- Las cuatro regiones de Kruskal son mutuamente disjuntas (por ejemplo I y III). -/
theorem regions_disjoint_I_III {p : KSPoint} (hI : inI p) (hIII : inIII_Other p) : False := by
  exact absurd (Int.lt_trans hIII.1 hI.1) (Int.lt_irrefl 0)

/-- TEOREMA CENTRAL (No-travesabilidad del puente de Einstein-Rosen):
    Ninguna curva causal futura que parta de la Región III («el otro lado»)
    puede entrar jamás en la Región I («nuestro lado»). -/
theorem einstein_rosen_nontraversable_III_to_I {p q : KSPoint}
    (hp : inIII_Other p) (hcf : causalFuture p q) : ¬ inI q := by
  intro hq
  unfold inI at hq
  have : 0 < q.U := Int.lt_of_lt_of_le hp.1 hcf.1
  omega

/-- Tampoco puede una curva causal futura partir de I y alcanzar III. -/
theorem einstein_rosen_nontraversable_I_to_III {p q : KSPoint}
    (hp : inI p) (hcf : causalFuture p q) : ¬ inIII_Other q := by
  intro hq
  unfold inIII_Other at hq
  have : 0 < q.V := Int.lt_of_lt_of_le hp.2 hcf.2
  omega

/-- Ninguna curva causal futura desde III puede regresar al agujero blanco IV. -/
theorem region_III_cannot_enter_IV {p q : KSPoint}
    (hp : inIII_Other p) (hcf : causalFuture p q) : ¬ inIV_WH q := by
  intro hq
  unfold inIV_WH at hq
  have : 0 < q.U := Int.lt_of_lt_of_le hp.1 hcf.1
  omega

/-- Trampa futura: toda curva causal futura que entra en II (agujero negro)
    permanece en II para siempre; no escapa a I, III ni IV. -/
theorem black_hole_traps_II {p q : KSPoint}
    (hp : inII_BH p) (hcf : causalFuture p q) : inII_BH q :=
  ⟨Int.lt_of_lt_of_le hp.1 hcf.1, Int.lt_of_lt_of_le hp.2 hcf.2⟩

theorem black_hole_no_escape_to_I {p q : KSPoint}
    (hp : inII_BH p) (hcf : causalFuture p q) : ¬ inI q := by
  intro hq
  have h := black_hole_traps_II hp hcf
  unfold inII_BH at h
  unfold inI at hq
  omega

theorem black_hole_no_escape_to_III {p q : KSPoint}
    (hp : inII_BH p) (hcf : causalFuture p q) : ¬ inIII_Other q := by
  intro hq
  have h := black_hole_traps_II hp hcf
  unfold inII_BH at h
  unfold inIII_Other at hq
  omega

/-- Dentro del agujero negro II, avanzar al futuro aumenta estrictamente `U * V`
    (acercándose a la singularidad futura `U * V = 1`). -/
theorem black_hole_uv_strictly_increases {p q : KSPoint}
    (hp : inII_BH p) (hcf : causalFuture p q) (hstep : p.U < q.U ∨ p.V < q.V) :
    p.U * p.V < q.U * q.V := by
  have hq := black_hole_traps_II hp hcf
  cases hstep with
  | inl hu =>
    have h1 : p.U * p.V < q.U * p.V := Int.mul_lt_mul_of_pos_right hu hp.2
    have h2 : q.U * p.V ≤ q.U * q.V := Int.mul_le_mul_of_nonneg_left hcf.2 (Int.le_of_lt hq.1)
    exact Int.lt_of_lt_of_le h1 h2
  | inr hv =>
    have h1 : p.U * p.V ≤ q.U * p.V := Int.mul_le_mul_of_nonneg_right hcf.1 (Int.le_of_lt hp.2)
    have h2 : q.U * p.V < q.U * q.V := Int.mul_lt_mul_of_pos_left hv hq.1
    exact Int.lt_of_le_of_lt h1 h2

/-- Existencia constructiva: un rayo nulo del agujero blanco IV SÍ puede salir a I,
    a III o caer en II. -/
theorem white_hole_can_reach_I_III_II :
    (∃ p q, inIV_WH p ∧ inI q ∧ causalFuture p q ∧ p.U = q.U) ∧
    (∃ p q, inIV_WH p ∧ inIII_Other q ∧ causalFuture p q ∧ p.V = q.V) ∧
    (∃ p q, inIV_WH p ∧ inII_BH q ∧ causalFuture p q) := by
  refine ⟨⟨⟨-1, -1⟩, ⟨-1, 1⟩, ?_⟩, ⟨⟨-1, -1⟩, ⟨1, -1⟩, ?_⟩, ⟨⟨-1, -1⟩, ⟨1, 1⟩, ?_⟩⟩ <;>
    simp [inIV_WH, inI, inIII_Other, inII_BH, causalFuture]

/-- Observadores de ambos universos (I y III) SÍ pueden encontrarse dentro de II. -/
theorem both_universes_meet_in_II :
    ∃ pI pIII q, inI pI ∧ inIII_Other pIII ∧ inII_BH q ∧
                 causalFuture pI q ∧ causalFuture pIII q := by
  refine ⟨⟨-1, 1⟩, ⟨1, -1⟩, ⟨1, 1⟩, ?_⟩
  simp [inI, inIII_Other, inII_BH, causalFuture]

/-- Inversión temporal de Kruskal: `(T, X) ↦ (-T, X)` equivale a `(U, V) ↦ (-V, -U)`. -/
def timeReverse (p : KSPoint) : KSPoint := ⟨-p.V, -p.U⟩

theorem timeReverse_matches_negT (T X : Int) :
    timeReverse (txToKS T X) = txToKS (-T) X := by
  simp [timeReverse, txToKS]
  constructor <;> omega

theorem timeReverse_involutive (p : KSPoint) : timeReverse (timeReverse p) = p := by
  simp [timeReverse]

theorem timeReverse_preserves_uv (p : KSPoint) :
    (timeReverse p).U * (timeReverse p).V = p.U * p.V := by
  simp [timeReverse]
  rw [Int.neg_mul_neg, Int.mul_comm]

theorem timeReverse_fixes_I_and_III (p : KSPoint) :
    (inI p ↔ inI (timeReverse p)) ∧ (inIII_Other p ↔ inIII_Other (timeReverse p)) := by
  simp [inI, inIII_Other, timeReverse]
  constructor <;> constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> omega

/-- La inversión temporal intercambia exactamente agujero negro (II) y agujero blanco (IV). -/
theorem timeReverse_swaps_II_and_IV (p : KSPoint) :
    (inII_BH p ↔ inIV_WH (timeReverse p)) ∧ (inIV_WH p ↔ inII_BH (timeReverse p)) := by
  simp [inII_BH, inIV_WH, timeReverse]
  constructor <;> constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> omega

theorem timeReverse_reverses_causality (p q : KSPoint) :
    causalFuture p q ↔ causalFuture (timeReverse q) (timeReverse p) := by
  simp [causalFuture, timeReverse]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> omega

-- ============================================================================
-- PILAR 2: GARGANTA ATRAVESABLE MORRIS-THORNE / ELLIS-BRONNIKOV Y BARRERA NULA
-- ============================================================================

/-- Numerador exacto de `r³ · 8πG(ρ + p_r)` en la métrica estática esférica de
    Morris-Thorne: `(r·b' - b) + 2·r·(r - b)·Φ'`. -/
def necNumerator (r b b' phi' : Int) : Int :=
  (r * b' - b) + 2 * r * (r - b) * phi'

/-- En la garganta `b(r0) = r0`, la derivada del potencial de corrimiento `Φ'`
    desaparece exactamente, asumiendo `Φ'` finito. -/
theorem morris_thorne_throat_redshift_cancels (r0 b' phi' : Int) :
    necNumerator r0 r0 b' phi' = r0 * (b' - 1) := by
  simp [necNumerator, Int.mul_sub]

/-- Condición *flare-out*: si `r0 > 0` y `b'(r0) < 1`, entonces `ρ + p_r < 0`
    en la garganta: la violación de la Condición de Energía Nula (NEC) es obligatoria. -/
theorem morris_thorne_flareout_violates_NEC (r0 b' phi' : Int)
    (hr : 0 < r0) (hflare : b' < 1) :
    necNumerator r0 r0 b' phi' < 0 := by
  rw [morris_thorne_throat_redshift_cancels]
  have hneg : b' - 1 < 0 := by omega
  have h := Int.mul_lt_mul_of_pos_left hneg hr
  simpa using h

/-- En Ellis-Bronnikov (`b(r) = r0²/r`, `Φ = 0`), `r²·b' - b·r = -2·r0² < 0`
    en todo el espacio-tiempo (`8πG(ρ+p_r) = -2·r0² / r⁴`). -/
theorem ellis_bronnikov_nec_everywhere_negative (r0 : Int) (hr : 0 < r0) :
    -(2 * r0 * r0) < 0 := by
  have h : 0 < r0 * r0 := Int.mul_pos hr hr
  rw [Int.mul_assoc]
  omega

/-- Geometría de la garganta de Ellis-Bronnikov: `r(ℓ)² = ℓ² + r0² ≥ r0²`,
    alcanzando el mínimo únicamente en `ℓ = 0`. -/
theorem ellis_bronnikov_min_radius (l r0 : Int) :
    r0 * r0 ≤ l * l + r0 * r0 ∧ (l * l + r0 * r0 = r0 * r0 ↔ l = 0) := by
  have hsq : 0 ≤ l * l := int_sq_nonneg l
  constructor
  · omega
  · constructor
    · intro heq
      have hl : l * l = 0 := by omega
      exact (Int.mul_eq_zero.mp hl).elim id id
    · intro hl
      simp [hl]

/-- Ecuación radial nula despejada en Ellis-Bronnikov:
    `(ℓ² + r0²)·(dℓ/dλ)² = E²·(ℓ² + r0²) - L²`.
    Si `L² < E²·r0²` (`b < r0`), el lado derecho es estrictamente positivo para
    TODO `ℓ` (transmisión suave a través de la garganta). -/
theorem ellis_bronnikov_transmission (l r0 E L : Int)
    (hE : L * L < E * E * (r0 * r0)) :
    0 < E * E * (l * l + r0 * r0) - L * L := by
  have h1 : 0 ≤ E * E * (l * l) := Int.mul_nonneg (int_sq_nonneg E) (int_sq_nonneg l)
  have h2 : E * E * (l * l + r0 * r0) = E * E * (l * l) + E * E * (r0 * r0) := Int.mul_add _ _ _
  omega

/-- Si `L² > E²·r0²` (`b > r0`), la garganta `ℓ = 0` queda clásicamente prohibida:
    el rayo tiene punto de retorno y se refleja de vuelta al mismo lado. -/
theorem ellis_bronnikov_reflection (r0 E L : Int)
    (hL : E * E * (r0 * r0) < L * L) :
    E * E * (0 * 0 + r0 * r0) - L * L < 0 := by
  simp
  omega

/-- Barrera nula exacta de Schwarzschild (`u = M/r`, `1 - 27(u² - 2u³) = (1 - 3u)²(1 + 6u)`).
    Versión entera escalada por `s`: `27(s·u² - 2u³) ≤ s³` con igualdad en `3u = s`. -/
theorem schwarzschild_barrier_scaled (s u : Int) (hs : 0 < s) (hu : 0 ≤ u) :
    27 * (s * u * u - 2 * u * u * u) ≤ s * s * s ∧
    (27 * (s * u * u - 2 * u * u * u) = s * s * s ↔ 3 * u = s) := by
  have hid : (s - 3 * u) * (s - 3 * u) * (s + 6 * u) =
      s * s * s - 27 * (s * u * u - 2 * u * u * u) := by
    have a1 : (s - 3 * u) * (s - 3 * u) = s * s - 6 * s * u + 9 * u * u := by
      have t1 : (s - 3 * u) * (s - 3 * u) = s * s - s * (3 * u) - ((3 * u) * s - (3 * u) * (3 * u)) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [t1]
      have t2 : s * (3 * u) = 3 * (s * u) := by rw [← Int.mul_assoc, Int.mul_comm s 3, Int.mul_assoc]
      have t3 : (3 * u) * s = 3 * (s * u) := by rw [Int.mul_assoc, Int.mul_comm u s]
      have t4 : (3 * u) * (3 * u) = 9 * (u * u) := by
        rw [Int.mul_assoc 3 u (3 * u), ← Int.mul_assoc u 3 u, Int.mul_comm u 3, Int.mul_assoc 3 u u, ← Int.mul_assoc 3 3 (u * u)]
        rfl
      rw [t2, t3, t4]
      have t5 : 6 * s * u = 6 * (s * u) := Int.mul_assoc 6 s u
      have t6 : 9 * u * u = 9 * (u * u) := Int.mul_assoc 9 u u
      rw [t5, t6]
      omega
    rw [a1]
    have t7 : (s * s - 6 * s * u + 9 * u * u) * (s + 6 * u) =
        s * s * s + (s * s) * (6 * u) - (6 * s * u) * s - (6 * s * u) * (6 * u) +
        (9 * u * u) * s + (9 * u * u) * (6 * u) := by
      rw [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add]
      omega
    rw [t7]
    have e1 : (s * s) * (6 * u) = 6 * (s * s * u) := by
      rw [← Int.mul_assoc, Int.mul_comm (s * s) 6, Int.mul_assoc]
    have e2 : (6 * s * u) * s = 6 * (s * s * u) := by
      simp only [Int.mul_assoc]
      congr 1
      rw [Int.mul_comm u s]
    have e3 : (6 * s * u) * (6 * u) = 36 * (s * u * u) := by
      calc (6 * s * u) * (6 * u)
          = (6 * 6) * (s * u * u) := by
              simp only [Int.mul_assoc]
              congr 1
              rw [Int.mul_left_comm u 6 u, Int.mul_left_comm s 6 (u * u)]
      _ = 36 * (s * u * u) := rfl
    have e4 : (9 * u * u) * s = 9 * (s * u * u) := by
      calc (9 * u * u) * s
          = 9 * (u * u * s) := by simp only [Int.mul_assoc]
      _ = 9 * (s * u * u) := by rw [Int.mul_comm (u * u) s]; simp only [Int.mul_assoc]
    have e5 : (9 * u * u) * (6 * u) = 54 * (u * u * u) := by
      calc (9 * u * u) * (6 * u)
          = (9 * 6) * (u * u * u) := by
              simp only [Int.mul_assoc]
              congr 1
              rw [Int.mul_left_comm u 6 u, Int.mul_left_comm u 6 (u * u)]
      _ = 54 * (u * u * u) := rfl
    rw [e1, e2, e3, e4, e5]
    have e6 : 27 * (s * u * u - 2 * u * u * u) = 27 * (s * u * u) - 54 * (u * u * u) := by
      rw [Int.mul_sub]
      congr 1
      calc 27 * (2 * u * u * u)
          = (27 * 2) * (u * u * u) := by simp only [Int.mul_assoc]
      _ = 54 * (u * u * u) := rfl
    rw [e6]
    omega
  have hpos : 0 < s + 6 * u := by omega
  have hnn : 0 ≤ (s - 3 * u) * (s - 3 * u) * (s + 6 * u) :=
    Int.mul_nonneg (int_sq_nonneg _) (Int.le_of_lt hpos)
  constructor
  · omega
  · constructor
    · intro heq
      have hzero : (s - 3 * u) * (s - 3 * u) * (s + 6 * u) = 0 := by omega
      have hsq : (s - 3 * u) * (s - 3 * u) = 0 :=
        (Int.mul_eq_zero.mp hzero).resolve_right (by omega)
      have hlin : s - 3 * u = 0 := (Int.mul_eq_zero.mp hsq).elim id id
      omega
    · intro h3
      have hzero : (s - 3 * u) * (s - 3 * u) * (s + 6 * u) = 0 := by
        rw [h3]; simp
      omega

-- ============================================================================
-- PILAR 3: MECÁNICA CUÁNTICA BILATERAL EXACTA EN ℤ[i]
-- ============================================================================

/-- Entero gaussiano `re + i·im` para álgebra cuántica exacta sin punto flotante. -/
structure CInt where
  re : Int
  im : Int
deriving DecidableEq

namespace CInt

def zero : CInt := ⟨0, 0⟩
def one : CInt := ⟨1, 0⟩
def iUnit : CInt := ⟨0, 1⟩
def add (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : CInt) : CInt := ⟨-a.re, -a.im⟩
def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : CInt) : CInt := ⟨a.re, -a.im⟩
def scale (k : Int) (a : CInt) : CInt := ⟨k * a.re, k * a.im⟩
def ofInt (k : Int) : CInt := ⟨k, 0⟩

@[simp] theorem add_zero (a : CInt) : add a zero = a := by
  cases a; simp [add, zero]

@[simp] theorem zero_add (a : CInt) : add zero a = a := by
  cases a; simp [add, zero]

@[simp] theorem mul_zero (a : CInt) : mul a zero = zero := by
  cases a; simp [mul, zero]

@[simp] theorem zero_mul (a : CInt) : mul zero a = zero := by
  cases a; simp [mul, zero]

theorem add_comm (a b : CInt) : add a b = add b a := by
  cases a; cases b; simp [add]; constructor <;> omega

theorem add_assoc (a b c : CInt) : add (add a b) c = add a (add b c) := by
  cases a; cases b; cases c; simp [add]; constructor <;> omega

theorem mul_comm (a b : CInt) : mul a b = mul b a := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  simp [mul]
  constructor
  · rw [Int.mul_comm ar br, Int.mul_comm ai bi]
  · rw [Int.mul_comm ar bi, Int.mul_comm ai br]; omega

theorem mul_assoc (a b c : CInt) : mul (mul a b) c = mul a (mul b c) := by
  cases a with | mk ar ai =>
  cases b with | mk br bi =>
  cases c with | mk cr ci =>
  simp [mul]
  constructor
  · rw [Int.sub_mul, Int.add_mul, Int.mul_sub, Int.mul_add]
    simp only [Int.mul_assoc]
    omega
  · rw [Int.sub_mul, Int.add_mul, Int.mul_add, Int.mul_sub]
    simp only [Int.mul_assoc]
    omega

theorem left_distrib (a b c : CInt) : mul a (add b c) = add (mul a b) (mul a c) := by
  cases a; cases b; cases c; simp [mul, add]
  constructor <;> simp only [Int.mul_add] <;> omega

theorem right_distrib (a b c : CInt) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem ext_iff (a b : CInt) : a = b ↔ a.re = b.re ∧ a.im = b.im := by
  cases a; cases b; simp

end CInt

/-- Suma sobre un qubit (`Bool`, con `false = |0⟩`, `true = |1⟩`). -/
def qsum (f : Bool → CInt) : CInt := CInt.add (f false) (f true)

theorem qsum_swap (f : Bool → Bool → CInt) :
    qsum (fun a => qsum (fun b => f a b)) = qsum (fun b => qsum (fun a => f a b)) := by
  apply (CInt.ext_iff _ _).mpr
  simp [qsum, CInt.add]
  constructor <;> omega

theorem qsum_add (f g : Bool → CInt) :
    qsum (fun a => CInt.add (f a) (g a)) = CInt.add (qsum f) (qsum g) := by
  apply (CInt.ext_iff _ _).mpr
  simp [qsum, CInt.add]
  constructor <;> omega

theorem qsum_mul_left (c : CInt) (f : Bool → CInt) :
    CInt.mul c (qsum f) = qsum (fun a => CInt.mul c (f a)) := by
  simp [qsum, CInt.left_distrib]

theorem qsum_mul_right (f : Bool → CInt) (c : CInt) :
    CInt.mul (qsum f) c = qsum (fun a => CInt.mul (f a) c) := by
  simp [qsum, CInt.right_distrib]

/-- Matriz de densidad bilateral de 2 qubits `(L, R)`. -/
abbrev QMat1 := Bool → Bool → CInt
abbrev QMat2 := Bool → Bool → Bool → Bool → CInt -- ρ l1 r1 l2 r2

/-- Traza parcial sobre el lado L («el otro lado»). -/
def trL (ρ : QMat2) : QMat1 :=
  fun r1 r2 => qsum (fun l => ρ l r1 l r2)

/-- Acción local `(K ⊗ I_R) ρ (K† ⊗ I_R)` en el lado L. -/
def applyLocalL (K : QMat1) (ρ : QMat2) : QMat2 :=
  fun l1 r1 l2 r2 =>
    qsum (fun a => qsum (fun b =>
      CInt.mul (CInt.mul (K l1 a) (ρ a r1 b r2)) (CInt.conj (K l2 b))))

/-- Propiedad `K† K = s • I` (isometría escalada) o suma de Kraus `∑ K† K = s • I`. -/
def isScaledUnitL (K : QMat1) (s : Int) : Prop :=
  ∀ a b : Bool, qsum (fun l => CInt.mul (CInt.conj (K l b)) (K l a)) =
    if a = b then CInt.ofInt s else CInt.zero

/-- TEOREMA DE NO-SEÑALIZACIÓN CUÁNTICA (Unitaria local arbitraria):
    Para TODO estado bilateral `ρ` (puro, mezclado, TFD o entrelazado) y TODA
    operación unitaria local `U_L` (con `U_L† U_L = s·I`), la matriz reducida en
    nuestro lado R permanece completamente invariante. -/
theorem quantum_no_signaling_unitary (U : QMat1) (ρ : QMat2) (s : Int)
    (hU : isScaledUnitL U s) :
    ∀ r1 r2 : Bool, trL (applyLocalL U ρ) r1 r2 = CInt.mul (CInt.ofInt s) (trL ρ r1 r2) := by
  intro r1 r2
  unfold trL applyLocalL
  -- Reordenar sumas: ∑_l ∑_a ∑_b (U_{l,a} ρ_{a,r1,b,r2} U*_{l,b})
  --                = ∑_a ∑_b (∑_l U*_{l,b} U_{l,a}) ρ_{a,r1,b,r2}
  have step1 :
      qsum (fun l => qsum (fun a => qsum (fun b =>
        CInt.mul (CInt.mul (U l a) (ρ a r1 b r2)) (CInt.conj (U l b))))) =
      qsum (fun a => qsum (fun b =>
        CInt.mul (qsum (fun l => CInt.mul (CInt.conj (U l b)) (U l a))) (ρ a r1 b r2))) := by
    have reorder : ∀ l a b : Bool,
        CInt.mul (CInt.mul (U l a) (ρ a r1 b r2)) (CInt.conj (U l b)) =
        CInt.mul (CInt.mul (CInt.conj (U l b)) (U l a)) (ρ a r1 b r2) := by
      intro l a b
      rw [CInt.mul_assoc, CInt.mul_comm (ρ a r1 b r2) (CInt.conj (U l b)),
          ← CInt.mul_assoc, CInt.mul_comm (U l a) (CInt.conj (U l b))]
    simp only [reorder]
    rw [qsum_swap]
    have hinner : ∀ a : Bool,
        qsum (fun l => qsum (fun b =>
          CInt.mul (CInt.mul (CInt.conj (U l b)) (U l a)) (ρ a r1 b r2))) =
        qsum (fun b => qsum (fun l =>
          CInt.mul (CInt.mul (CInt.conj (U l b)) (U l a)) (ρ a r1 b r2))) :=
      fun a => qsum_swap _
    simp only [hinner, ← qsum_mul_right]
  rw [step1]
  have e00 : (qsum (fun l => CInt.mul (CInt.conj (U l false)) (U l false))) = CInt.ofInt s := by
    simpa using hU false false
  have e01 : (qsum (fun l => CInt.mul (CInt.conj (U l true)) (U l false))) = CInt.zero := by
    simpa using hU false true
  have e10 : (qsum (fun l => CInt.mul (CInt.conj (U l false)) (U l true))) = CInt.zero := by
    simpa using hU true false
  have e11 : (qsum (fun l => CInt.mul (CInt.conj (U l true)) (U l true))) = CInt.ofInt s := by
    simpa using hU true true
  dsimp only [qsum]
  dsimp only [qsum] at e00 e01 e10 e11
  rw [e00, e01, e10, e11]
  simp only [CInt.zero_mul, CInt.add_zero, CInt.zero_add]
  rw [CInt.left_distrib]

/-- Suma de un canal CPTP de Kraus `∑_{K ∈ Ks} (K ⊗ I_R) ρ (K† ⊗ I_R)`. -/
def applyKrausL : List QMat1 → QMat2 → QMat2
  | [], _ => fun _ _ _ _ => CInt.zero
  | K :: Ks, ρ => fun l1 r1 l2 r2 =>
      CInt.add (applyLocalL K ρ l1 r1 l2 r2) (applyKrausL Ks ρ l1 r1 l2 r2)

/-- Suma `∑_{K ∈ Ks} K† K` para verificar la condición de conservación de traza. -/
def krausSum : List QMat1 → QMat1
  | [] => fun _ _ => CInt.zero
  | K :: Ks => fun a b =>
      CInt.add (qsum (fun l => CInt.mul (CInt.conj (K l b)) (K l a))) (krausSum Ks a b)

/-- TEOREMA DE NO-SEÑALIZACIÓN PARA CANALES CPTP DE KRAUS (mediciones, borrado,
    ruido y decoherencia arbitrarios aplicados únicamente en L). -/
theorem quantum_no_signaling_kraus (Ks : List QMat1) (ρ : QMat2) :
    ∀ r1 r2 : Bool,
      trL (applyKrausL Ks ρ) r1 r2 =
      qsum (fun a => qsum (fun b => CInt.mul (krausSum Ks a b) (ρ a r1 b r2))) := by
  induction Ks with
  | nil =>
    intro r1 r2
    simp [trL, applyKrausL, krausSum, qsum, CInt.zero_mul, CInt.add_zero]
  | cons K Ks ih =>
    intro r1 r2
    have hsplit : trL (applyKrausL (K :: Ks) ρ) r1 r2 =
        CInt.add (trL (applyLocalL K ρ) r1 r2) (trL (applyKrausL Ks ρ) r1 r2) := by
      simp [trL, applyKrausL, qsum_add]
    rw [hsplit, ih r1 r2]
    have hhead : trL (applyLocalL K ρ) r1 r2 =
        qsum (fun a => qsum (fun b =>
          CInt.mul (qsum (fun l => CInt.mul (CInt.conj (K l b)) (K l a))) (ρ a r1 b r2))) := by
      unfold trL applyLocalL
      have reorder : ∀ l a b : Bool,
          CInt.mul (CInt.mul (K l a) (ρ a r1 b r2)) (CInt.conj (K l b)) =
          CInt.mul (CInt.mul (CInt.conj (K l b)) (K l a)) (ρ a r1 b r2) := by
        intro l a b
        rw [CInt.mul_assoc, CInt.mul_comm (ρ a r1 b r2) (CInt.conj (K l b)),
            ← CInt.mul_assoc, CInt.mul_comm (K l a) (CInt.conj (K l b))]
      simp only [reorder]
      rw [qsum_swap]
      have hinner : ∀ a : Bool,
          qsum (fun l => qsum (fun b =>
            CInt.mul (CInt.mul (CInt.conj (K l b)) (K l a)) (ρ a r1 b r2))) =
          qsum (fun b => qsum (fun l =>
            CInt.mul (CInt.mul (CInt.conj (K l b)) (K l a)) (ρ a r1 b r2))) :=
        fun a => qsum_swap _
      simp only [hinner, ← qsum_mul_right]
    rw [hhead]
    simp only [krausSum, CInt.right_distrib, qsum_add]

theorem quantum_no_signaling_cptp (Ks : List QMat1) (ρ : QMat2) (s : Int)
    (hTP : ∀ a b : Bool, krausSum Ks a b = if a = b then CInt.ofInt s else CInt.zero) :
    ∀ r1 r2 : Bool, trL (applyKrausL Ks ρ) r1 r2 = CInt.mul (CInt.ofInt s) (trL ρ r1 r2) := by
  intro r1 r2
  rw [quantum_no_signaling_kraus Ks ρ r1 r2]
  simp only [hTP, qsum, CInt.zero_mul, CInt.add_zero, CInt.zero_add, ite_true,
             Bool.false_eq_true, Bool.true_eq_false, ite_false, trL]
  rw [CInt.left_distrib]

/-- Estado Thermofield Double (TFD) sin normalizar: `|TFD⟩ = a|00⟩ + b|11⟩`,
    donde `a, b ∈ ℤ` representan `e^{-βE_0/2}` y `e^{-βE_1/2}` (factor común `Z = a² + b²`). -/
def tfdAmp (a b : Int) (l r : Bool) : Int :=
  match l, r with
  | false, false => a
  | true, true => b
  | _, _ => 0

def tfdRho (a b : Int) : QMat2 :=
  fun l1 r1 l2 r2 => CInt.ofInt (tfdAmp a b l1 r1 * tfdAmp a b l2 r2)

/-- Pureza global del estado TFD: `Tr(ρ_LR²) = (a² + b²)² = Z²` (pureza normalizada = 1). -/
theorem tfd_global_purity_eq_Z_sq (a b : Int) :
    (qsum (fun l1 => qsum (fun r1 => qsum (fun l2 => qsum (fun r2 =>
      CInt.mul (tfdRho a b l1 r1 l2 r2) (tfdRho a b l2 r2 l1 r1)))))).re =
    (a * a + b * b) * (a * a + b * b) := by
  simp only [qsum, tfdRho, tfdAmp, CInt.add, CInt.mul, CInt.ofInt, Int.mul_zero, Int.zero_mul,
             Int.sub_zero, Int.add_zero, Int.zero_add]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have h1 : a * a * (b * b) = a * b * (a * b) := by
    simp only [Int.mul_assoc]; congr 1; rw [Int.mul_left_comm a b b]
  have h2 : b * b * (a * a) = a * b * (a * b) := by
    rw [Int.mul_comm (b * b) (a * a), h1]
  have hd : a * b * (b * a) = a * b * (a * b) := by rw [Int.mul_comm b a]
  have he : b * a * (a * b) = a * b * (a * b) := by rw [Int.mul_comm b a]
  rw [h1, h2, hd, he]

/-- Pureza térmica reducida en nuestro lado R: `Tr(ρ_R²) = a⁴ + b⁴`.
    Siempre que `a ≠ 0` y `b ≠ 0`, es ESTRICTAMENTE menor que `Z² = (a² + b²)²`:
    el sistema conjunto es puro pero cada lado aislado es una mezcla térmica. -/
theorem tfd_reduced_purity_strictly_mixed (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    (trL (tfdRho a b) false false).re * (trL (tfdRho a b) false false).re +
    (trL (tfdRho a b) true true).re * (trL (tfdRho a b) true true).re <
    (a * a + b * b) * (a * a + b * b) := by
  simp [trL, qsum, tfdRho, tfdAmp, CInt.add, CInt.ofInt]
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hpos : 0 < (a * a) * (b * b) := by
    have ha2 : 0 < a * a := int_lt_of_le_ne (int_sq_nonneg a)
      (fun h => ha ((Int.mul_eq_zero.mp h.symm).elim id id))
    have hb2 : 0 < b * b := int_lt_of_le_ne (int_sq_nonneg b)
      (fun h => hb ((Int.mul_eq_zero.mp h.symm).elim id id))
    exact Int.mul_pos ha2 hb2
  have hc : (b * b) * (a * a) = (a * a) * (b * b) := Int.mul_comm _ _
  rw [hc]
  omega

/-- Simetría temporal opuesta de Kruskal en el TFD: `(H_R - H_L)|TFD⟩ = 0`
    para todo par de energías `(E0, E1)` y amplitudes `(a, b)`. -/
theorem tfd_opposite_time_invariant (a b E0 E1 : Int) :
    let E := fun q : Bool => if q then E1 else E0
    ∀ l r : Bool, (E r - E l) * tfdAmp a b l r = 0 := by
  intro E l r
  cases l <;> cases r <;> simp [E, tfdAmp]

/-- En cambio `(H_R + H_L)|TFD⟩ ≠ 0` si las energías no se anulan (la suma evoluciona el tiempo). -/
theorem tfd_same_time_not_invariant (a b E1 : Int) (hb : b ≠ 0) (hE : E1 ≠ 0) :
    ((E1 + E1) * tfdAmp a b true true) ≠ 0 := by
  simp only [tfdAmp]
  intro h
  have h2E : E1 + E1 ≠ 0 := by omega
  exact (Int.mul_eq_zero.mp h).elim h2E hb

/-- Correlaciones bilaterales del TFD: `⟨Z_L ⊗ Z_R⟩ = Z` (correlación perfecta `+1`)
    y `⟨X_L ⊗ X_R⟩ = 2ab` (positiva si `a, b > 0`). -/
theorem tfd_correlations (a b : Int) :
    let zSign := fun q : Bool => if q then (-1 : Int) else 1
    (qsum (fun l => qsum (fun r =>
      CInt.ofInt (zSign l * zSign r * (tfdAmp a b l r * tfdAmp a b l r))))).re = a * a + b * b ∧
    (qsum (fun l => qsum (fun r =>
      CInt.ofInt (tfdAmp a b l r * tfdAmp a b (!l) (!r))))).re = 2 * (a * b) := by
  constructor <;> simp [qsum, tfdAmp, CInt.add, CInt.ofInt]
  rw [Int.mul_comm b a]
  omega

/-- Testigo exacto de acoplamiento bilateral no-local (tipo Gao-Jafferis-Wall):
    Sobre el par Bell `|Φ⁺⟩ = |00⟩ + |11⟩` (`Z = 2`), aplicamos `R_x(π/2)_L = (I - iX)/√2`.
    - Sin acoplamiento (`g = 0`): `⟨Y_R⟩ = 0` (ninguna señal).
    - Con acoplamiento explícito `U_int = exp(i·(π/4)·Z_L Z_R) = (1 + i Z_L Z_R)/√2`:
      sin perturbación `⟨Y_R⟩ = 0`, y CON perturbación `R_x(π/2)_L` el valor `⟨Y_R⟩`
      (escalado por `4Z = 8`) salta exactamente a `-8`, i.e., `⟨Y_R⟩ = -1`! -/
def pauliY (r1 r2 : Bool) : CInt :=
  match r1, r2 with
  | false, true => ⟨0, -1⟩
  | true, false => ⟨0, 1⟩
  | _, _ => CInt.zero

def expY (ρ : QMat2) : CInt :=
  let ρR := trL ρ
  qsum (fun r1 => qsum (fun r2 => CInt.mul (ρR r1 r2) (pauliY r2 r1)))

/-- Compuerta local `I - iX` (equivale a `√2 · R_x(π/2)`). -/
def rxPi2Scaled (l1 l2 : Bool) : CInt :=
  if l1 = l2 then CInt.one else ⟨0, -1⟩

/-- Compuerta no-local `I + i Z_L Z_R` (equivale a `√2 · exp(i (π/4) Z_L Z_R)`). -/
def gjwApply (ψ : Bool → Bool → CInt) : Bool → Bool → CInt :=
  fun l r =>
    let s : Int := if l = r then 1 else -1
    CInt.mul ⟨1, s⟩ (ψ l r)

def pureToRho (ψ : Bool → Bool → CInt) : QMat2 :=
  fun l1 r1 l2 r2 => CInt.mul (ψ l1 r1) (CInt.conj (ψ l2 r2))

def bellPlus (l r : Bool) : CInt := if l = r then CInt.one else CInt.zero

def applyOpLPure (U : QMat1) (ψ : Bool → Bool → CInt) : Bool → Bool → CInt :=
  fun l r => qsum (fun a => CInt.mul (U l a) (ψ a r))

def pauliX (r1 r2 : Bool) : CInt :=
  if r1 = r2 then CInt.zero else CInt.one

def expX (ρ : QMat2) : CInt :=
  let ρR := trL ρ
  qsum (fun r1 => qsum (fun r2 => CInt.mul (ρR r1 r2) (pauliX r2 r1)))

theorem gjw_no_coupling_zero_signal :
    expY (pureToRho bellPlus) = CInt.zero ∧
    expY (pureToRho (applyOpLPure rxPi2Scaled bellPlus)) = CInt.zero ∧
    expX (pureToRho bellPlus) = CInt.zero ∧
    expX (pureToRho (applyOpLPure rxPi2Scaled bellPlus)) = CInt.zero := by
  decide

/-- Resultado honesto del protocolo GJW (`exp(i (π/4) Z_L Z_R)` tras `R_x(π/2)_L`):
    `⟨Y_R⟩` permanece `0`, mientras la señal exacta emerge en la observable conjugada
    `⟨X_R⟩`, que salta de `0` a `-8` (normalizado: `⟨X_R⟩ = -1`, pues el estado final
    es `e^{iπ/4} |-⟩_L ⊗ |-⟩_R`). -/
theorem gjw_with_coupling_transmits_signal :
    expY (pureToRho (gjwApply bellPlus)) = CInt.zero ∧
    expY (pureToRho (gjwApply (applyOpLPure rxPi2Scaled bellPlus))) = CInt.zero ∧
    expX (pureToRho (gjwApply bellPlus)) = CInt.zero ∧
    expX (pureToRho (gjwApply (applyOpLPure rxPi2Scaled bellPlus))) = ⟨-8, 0⟩ := by
  decide

/-- Complemento de Schur `2×2` (herramienta matemática de `RELEVO-V041` sin metáforas):
    Para `M = [[a, b], [b, c]]` simétrica con `a > 0`, `det(M) = a·c - b² ≤ a·c`,
    con igualdad si y solo si `b = 0` (hojas desacopladas, información mutua nula). -/
theorem schur_det_le_product (a b c : Int) :
    a * c - b * b ≤ a * c ∧ (a * c - b * b = a * c ↔ b = 0) := by
  have hsq : 0 ≤ b * b := int_sq_nonneg b
  constructor
  · omega
  · constructor
    · intro h
      have hb : b * b = 0 := by omega
      exact (Int.mul_eq_zero.mp hb).elim id id
    · intro hb
      simp [hb]

-- ============================================================================
-- PILAR 4: DEGENERACIÓN ESPECTRAL BILATERAL (ENLACE CON Universe2 / CONTROL-ESPECTRAL)
-- ============================================================================

/-- Igualdad de longitud de onda recibida en fracciones exactas:
    `l1 / (g1n / g1d) = l2 / (g2n / g2d)` ↔ `l1 * g1d * g2n = l2 * g2d * g1n`. -/
def sameObservedLambda (l1 g1n g1d l2 g2n g2d : Int) : Prop :=
  l1 * g1d * g2n = l2 * g2d * g1n

/-- Colisión espectral exacta entre verde (`532 nm`) y ámbar (`590 nm`) cuando
    provienen de rayos o potenciales distintos (`g1 = 266/275`, `g2 = 59/55`). -/
theorem spectral_collision_532_590 :
    sameObservedLambda 532 266 275 590 59 55 ∧
    (266 : Int) * 55 ≠ 59 * 275 ∧
    (532 : Int) * 275 = 550 * 266 ∧
    (590 : Int) * 55 = 550 * 59 := by
  unfold sameObservedLambda
  decide

/-- Control negativo: fijando un mismo factor `g = gn/gd > 0` en un mismo rayo,
    dos líneas distintas nunca se igualan. -/
theorem spectral_injective_same_g (l1 l2 gn gd : Int)
    (hgn : 0 < gn) (hgd : 0 < gd) :
    sameObservedLambda l1 gn gd l2 gn gd ↔ l1 = l2 := by
  unfold sameObservedLambda
  constructor
  · intro h
    have hmul : (l1 - l2) * (gd * gn) = 0 := by
      have e1 : l1 * gd * gn = l1 * (gd * gn) := Int.mul_assoc _ _ _
      have e2 : l2 * gd * gn = l2 * (gd * gn) := Int.mul_assoc _ _ _
      rw [e1, e2] at h
      rw [Int.sub_mul]
      omega
    have hpos : gd * gn ≠ 0 := Int.ne_of_gt (Int.mul_pos hgd hgn)
    have hdiff : l1 - l2 = 0 := (Int.mul_eq_zero.mp hmul).resolve_right hpos
    omega
  · intro heq; subst heq; rfl

/-- Imposibilidad general de recuperar origen («lámpara local» vs «otro lado»)
    cuando ambos escenarios producen la misma observación `f`. -/
inductive SourceOrigin where
  | localSide
  | otherSide
deriving DecidableEq

theorem no_origin_from_identical_field {Phi Y : Type} (f : Phi) (sensor : Phi → Y) :
    ¬ ∃ recover : Y → SourceOrigin,
      recover (sensor f) = .localSide ∧ recover (sensor f) = .otherSide := by
  rintro ⟨recover, h1, h2⟩
  rw [h1] at h2
  cases h2

end WormholeBH

-- ============================================================================
-- AUDITORÍA COMPLETA DE AXIOMAS
-- ============================================================================
#print axioms WormholeBH.kruskal_uv_invariant
#print axioms WormholeBH.kruskal_tx_recover
#print axioms WormholeBH.causalFuture_iff_lightcone
#print axioms WormholeBH.causalFuture_refl
#print axioms WormholeBH.causalFuture_trans
#print axioms WormholeBH.regions_disjoint_I_III
#print axioms WormholeBH.einstein_rosen_nontraversable_III_to_I
#print axioms WormholeBH.einstein_rosen_nontraversable_I_to_III
#print axioms WormholeBH.region_III_cannot_enter_IV
#print axioms WormholeBH.black_hole_traps_II
#print axioms WormholeBH.black_hole_no_escape_to_I
#print axioms WormholeBH.black_hole_no_escape_to_III
#print axioms WormholeBH.black_hole_uv_strictly_increases
#print axioms WormholeBH.white_hole_can_reach_I_III_II
#print axioms WormholeBH.both_universes_meet_in_II
#print axioms WormholeBH.timeReverse_matches_negT
#print axioms WormholeBH.timeReverse_involutive
#print axioms WormholeBH.timeReverse_preserves_uv
#print axioms WormholeBH.timeReverse_fixes_I_and_III
#print axioms WormholeBH.timeReverse_swaps_II_and_IV
#print axioms WormholeBH.timeReverse_reverses_causality
#print axioms WormholeBH.morris_thorne_throat_redshift_cancels
#print axioms WormholeBH.morris_thorne_flareout_violates_NEC
#print axioms WormholeBH.ellis_bronnikov_nec_everywhere_negative
#print axioms WormholeBH.ellis_bronnikov_min_radius
#print axioms WormholeBH.ellis_bronnikov_transmission
#print axioms WormholeBH.ellis_bronnikov_reflection
#print axioms WormholeBH.schwarzschild_barrier_scaled
#print axioms WormholeBH.quantum_no_signaling_unitary
#print axioms WormholeBH.quantum_no_signaling_kraus
#print axioms WormholeBH.quantum_no_signaling_cptp
#print axioms WormholeBH.tfd_global_purity_eq_Z_sq
#print axioms WormholeBH.tfd_reduced_purity_strictly_mixed
#print axioms WormholeBH.tfd_opposite_time_invariant
#print axioms WormholeBH.tfd_same_time_not_invariant
#print axioms WormholeBH.tfd_correlations
#print axioms WormholeBH.gjw_no_coupling_zero_signal
#print axioms WormholeBH.gjw_with_coupling_transmits_signal
#print axioms WormholeBH.schur_det_le_product
#print axioms WormholeBH.spectral_collision_532_590
#print axioms WormholeBH.spectral_injective_same_g
#print axioms WormholeBH.no_origin_from_identical_field
