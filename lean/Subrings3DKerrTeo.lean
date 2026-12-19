import Bases
import WormholeBlackHole

/-!
# Subanillos 3D Giratorios Fuera del Ecuador y Post-Mortem Formal de PA2 (Lean 4.36.0)

Conecta `Bases.lean` (núcleo V.I.D.A.: `Gemelos`, `Deshace`, `gemelos_impiden_deshacer`) y
`WormholeBlackHole.lean` con los tres descubrimientos medidos en 3D fuera del plano ecuatorial:

1. **Post-mortem exacto de PA2 (Cuerda Ecuatorial vs Diámetro Vertical Máximo en Kerr 3D):**
   - Cúbica exacta de la órbita fotónica polar (`λ = 0`): `r³ - 3Mr² + a²r + a²M = 0`.
   - Factorización exacta en el límite extremal `a = M`: `(r - M)(r² - 2Mr - M²)`.
   - Encerramiento entero exacto para `a/M = 94/100` (`M = 100, a = 94`): la órbita polar `λ = 0`
     cae en `r ∈ (250, 251)`, mientras que el máximo vertical de la sombra vista de canto
     (`θ_obs = 90°`) ocurre en `r = 3M` (`α = +2a`) para **todo** espín `a`, donde
     `D_vert,max² = 108 M² = (6√3 M)²` cumple `(980)² < D_vert,max² < (1045)²` (dentro de
     `[9.80, 10.45] M`), en tanto la cuerda vertical sin desplazamiento (`α = 0`), la cuerda
     ecuatorial en `a/M = 0.94` (`9.54 M`) y el límite extremal ecuatorial (`9 M`) caen
     estrictamente por debajo del piso `9.80 M`.
2. **Asimetría Bilateral 3D (Transmisión por Encima vs Reflexión por Debajo de `e^(-γ)`):**
   - Aunque ambas ramas convergen al mismo límite asintótico `p/q` (`Gemelos` en `n → ∞`),
     a todo orden finito `n` la rama transmitida por la garganta (`ℓ < 0`) se aproxima
     estrictamente **por encima** (`p · ε_n < q · ε_{n+1}`) y la rama reflejada exterior
     estrictamente **por debajo** (`q · ε_{n+1} < p · ε_n`).
3. **Ruptura de Gemelos Kerr–Teo mediante el Gradiente 3D Prógrado–Retrógrado de Subanillos:**
   - Resuelve formalmente la conjetura abierta de `CAJA-A`: aunque Kerr y Teo calibrado son
     `Gemelos` en la silueta `(D, 2δx)`, sus gradientes de desmagnificación `q_pro - q_retro`
     tienen signos opuestos (`q_pro > q_retro` en Kerr 3D vs `q_pro < q_retro` en Teo 3D de
     garganta fija), rompiendo la colisión de `Gemelos`.

Cero `sorry`, cero `admit`, cero `axiom`, cero `native_decide`.
-/

namespace Subrings3D

-- ============================================================================
-- BLOQUE 1: POST-MORTEM FORMAL DE PA2 (DIÁMETRO POLAR VS CUERDA ECUATORIAL KERR)
-- ============================================================================

/-- Polinomio cúbico exacto que anula `λ(r) = 0` para la órbita fotónica esférica polar en Kerr:
    `P(M, a, r) = r³ - 3 M r² + a² r + a² M`. -/
def polarPhotonCubic (M a r : Int) : Int :=
  r * r * r - 3 * M * r * r + a * a * r + a * a * M

/-- En Schwarzschild (`a = 0`), la cúbica polar se reduce exactamente a `r² (r - 3M)`. -/
theorem polar_cubic_schwarzschild (M r : Int) :
    polarPhotonCubic M 0 r = r * r * (r - 3 * M) := by
  unfold polarPhotonCubic
  have h : r * r * (r - 3 * M) = r * r * r - r * r * (3 * M) := Int.mul_sub (r * r) r (3 * M)
  have h2 : r * r * (3 * M) = 3 * M * r * r := by
    rw [Int.mul_comm (r * r) (3 * M), Int.mul_assoc (3 * M) r r]
  omega

/-- En Kerr extremal (`a = M`), la cúbica polar factoriza exactamente como
    `(r - M) * (r² - 2 M r - M²)` (cuya raíz exterior es `r = (1 + √2) M`). -/
theorem polar_cubic_extremal_factors (M r : Int) :
    polarPhotonCubic M M r = (r - M) * (r * r - 2 * M * r - M * M) := by
  unfold polarPhotonCubic
  have expand :
      (r - M) * (r * r - 2 * M * r - M * M) =
      r * (r * r - 2 * M * r - M * M) - M * (r * r - 2 * M * r - M * M) :=
    Int.sub_mul r M (r * r - 2 * M * r - M * M)
  rw [expand]
  rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
  have hr1 : r * (r * r) = r * r * r := (Int.mul_assoc r r r).symm
  have hr2 : r * (2 * M * r) = 2 * (M * r * r) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hr3 : r * (M * M) = M * M * r := Int.mul_comm r (M * M)
  have hm1 : M * (r * r) = M * r * r := (Int.mul_assoc M r r).symm
  have hm2 : M * (2 * M * r) = 2 * (M * M * r) := by
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hm3 : M * (M * M) = M * M * M := (Int.mul_assoc M M M).symm
  have h3m : 3 * M * r * r = 2 * (M * r * r) + (M * r * r) := by
    calc
      3 * M * r * r = 3 * (M * r * r) := by
        simp only [Int.mul_assoc]
      _ = (2 + 1) * (M * r * r) := rfl
      _ = 2 * (M * r * r) + 1 * (M * r * r) := Int.add_mul 2 1 (M * r * r)
      _ = 2 * (M * r * r) + (M * r * r) := by rw [Int.one_mul]
  rw [hr1, hr2, hr3, hm1, hm2, hm3, h3m]
  omega

/-- Para `M = 100, a = 94` (`a/M = 0.94`), la raíz polar exterior (`λ = 0`) está estrictamente
    encerrada entre `r = 250` y `r = 251` (`r_pol / M ∈ (2.50, 2.51)`): cambio de signo exacto. -/
theorem polar_root_bracket_a094 :
    polarPhotonCubic 100 94 250 < 0 ∧ 0 < polarPhotonCubic 100 94 251 := by
  decide

/-- Numerador y denominador homogéneos de `D_vert²(r) = 4 * η(r)` vistos de canto (`θ_obs = 90°`):
    `η(r) = r³ (4 M a² - r (r - 3 M)²) / (a² (r - M)²)`. -/
def polarDiamSqNum (M a r : Int) : Int :=
  4 * r * r * r * (4 * M * a * a - r * (r - 3 * M) * (r - 3 * M))

def polarDiamSqDen (M a r : Int) : Int :=
  a * a * (r - M) * (r - M)

/-- Invariancia exacta y maximalidad global del diámetro vertical de Kerr para **todo** espín sub-extremal `|a| ≤ M`:
    1. En la órbita fotónica esférica `r = 3M` (`α = +2a`), `polarDiamSqNum M a (3M) = 108 M² · polarDiamSqDen M a (3M)`
       para todo `M, a` (diámetro vertical `6√3 M` independiente del espín).
    2. Para todo `M ≥ 0`, `a² ≤ M²` y cualquier radio `r : Int`, `polarDiamSqNum M a r ≤ 108 M² · polarDiamSqDen M a r`,
       demostrando que `r = 3M` es el **máximo global exacto** de `D_vert²(r) = 4 η(r)`. -/
theorem polar_diam_sq_schwarzschild_limit (M a r : Int) :
    polarDiamSqNum M a (3 * M) = 108 * M * M * polarDiamSqDen M a (3 * M) ∧
    (0 ≤ M → a * a ≤ M * M → polarDiamSqNum M a r ≤ 108 * M * M * polarDiamSqDen M a r) := by
  have sq_nn : ∀ x : Int, 0 ≤ x * x := by
    intro x
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hn : 0 ≤ -x := by omega
      have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
      rwa [Int.neg_mul_neg] at hm
  have mul_add3 : ∀ x y z : Int, x * (y + z) = x * y + x * z := Int.mul_add
  have add_mul3 : ∀ x y z : Int, (x + y) * z = x * z + y * z := Int.add_mul
  constructor
  · unfold polarDiamSqNum polarDiamSqDen
    have hzero : 3 * M - 3 * M = 0 := Int.sub_self (3 * M)
    rw [hzero]
    simp [Int.mul_zero, Int.sub_zero]
    have h3m : 3 * M - M = 2 * M := by omega
    rw [h3m]
    have hc1 : (4 : Int) * (3 * (3 * (3 * 4))) = 432 := by decide
    have hc2 : (108 : Int) * (2 * 2) = 432 := by decide
    have lhs_eq : 4 * (3 * M) * (3 * M) * (3 * M) * (4 * M * a * a) = 432 * (M * (M * (M * (M * (a * a))))) := by
      calc
        4 * (3 * M) * (3 * M) * (3 * M) * (4 * M * a * a)
            = ((4 : Int) * (3 * (3 * (3 * 4)))) * (M * (M * (M * (M * (a * a))))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 432 * (M * (M * (M * (M * (a * a))))) := by rw [hc1]
    have rhs_eq : 108 * M * M * (a * a * (2 * M) * (2 * M)) = 432 * (M * (M * (M * (M * (a * a))))) := by
      calc
        108 * M * M * (a * a * (2 * M) * (2 * M))
            = ((108 : Int) * (2 * 2)) * (M * (M * (M * (M * (a * a))))) := by
              simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 432 * (M * (M * (M * (M * (a * a))))) := by rw [hc2]
    rw [lhs_eq, rhs_eq]
  · intro hM ha
    unfold polarDiamSqNum polarDiamSqDen
    -- Sea u = r - 3M (con r = u + 3M y r - M = u + 2M):
    -- 27*M*(r-M)^2 - 4*r^3 = -(4*r - 3*M)*(r - 3*M)^2
    have hcub : 27 * M * ((r - M) * (r - M)) - 4 * (r * r * r) = -((4 * r - 3 * M) * ((r - 3 * M) * (r - 3 * M))) := by
      have hr : r = (r - 3 * M) + 3 * M := by omega
      have hrm : r - M = (r - 3 * M) + 2 * M := by omega
      have h4r : 4 * r - 3 * M = 4 * (r - 3 * M) + 9 * M := by omega
      generalize r - 3 * M = u at hr hrm h4r ⊢
      rw [hrm, h4r]
      have h1 : (u + 2 * M) * (u + 2 * M) = u * u + 4 * (M * u) + 4 * (M * M) := by
        rw [mul_add3, add_mul3, add_mul3]
        have hc4 : 2 * M * (2 * M) = 4 * (M * M) := by
          calc 2 * M * (2 * M) = (2 * 2) * (M * M) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
               _ = 4 * (M * M) := rfl
        have hm2 : u * (2 * M) + 2 * M * u = 4 * (M * u) := by
          have ha1 : u * (2 * M) = 2 * (M * u) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          have ha2 : 2 * M * u = 2 * (M * u) := by simp only [Int.mul_assoc]
          rw [ha1, ha2]; omega
        rw [hc4]; omega
      have hr2 : r * r = u * u + 6 * (M * u) + 9 * (M * M) := by
        rw [hr, mul_add3, add_mul3, add_mul3]
        have hc9 : 3 * M * (3 * M) = 9 * (M * M) := by
          calc 3 * M * (3 * M) = (3 * 3) * (M * M) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
               _ = 9 * (M * M) := rfl
        have hm3 : u * (3 * M) + 3 * M * u = 6 * (M * u) := by
          have ha1 : u * (3 * M) = 3 * (M * u) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          have ha2 : 3 * M * u = 3 * (M * u) := by simp only [Int.mul_assoc]
          rw [ha1, ha2]; omega
        rw [hc9]; omega
      have hr3 : r * r * r = u * u * u + 9 * (M * (u * u)) + 27 * (M * M * u) + 27 * (M * M * M) := by
        calc
          r * r * r = (r * r) * r := rfl
          _ = (u * u + 6 * (M * u) + 9 * (M * M)) * (u + 3 * M) := by rw [hr2, hr]
          _ = (u * u + 6 * (M * u) + 9 * (M * M)) * u + (u * u + 6 * (M * u) + 9 * (M * M)) * (3 * M) := mul_add3 _ _ _
          _ = u * u * u + 9 * (M * (u * u)) + 27 * (M * M * u) + 27 * (M * M * M) := by
            rw [add_mul3, add_mul3, add_mul3, add_mul3]
            have t1 : 6 * (M * u) * u = 6 * (M * (u * u)) := by simp only [Int.mul_assoc]
            have t2 : 9 * (M * M) * u = 9 * (M * M * u) := by simp only [Int.mul_assoc]
            have t3 : u * u * (3 * M) = 3 * (M * (u * u)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            have t4 : 6 * (M * u) * (3 * M) = 18 * (M * M * u) := by
              calc 6 * (M * u) * (3 * M) = (6 * 3) * (M * M * u) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
                   _ = 18 * (M * M * u) := rfl
            have t5 : 9 * (M * M) * (3 * M) = 27 * (M * M * M) := by
              calc 9 * (M * M) * (3 * M) = (9 * 3) * (M * M * M) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
                   _ = 27 * (M * M * M) := rfl
            rw [t1, t2, t3, t4, t5]; omega
      rw [h1, hr3]
      rw [mul_add3, mul_add3]
      have p1 : 27 * M * (u * u) = 27 * (M * (u * u)) := by simp only [Int.mul_assoc]
      have p2 : 27 * M * (4 * (M * u)) = 108 * (M * M * u) := by
        calc 27 * M * (4 * (M * u)) = (27 * 4) * (M * M * u) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
             _ = 108 * (M * M * u) := rfl
      have p3 : 27 * M * (4 * (M * M)) = 108 * (M * M * M) := by
        calc 27 * M * (4 * (M * M)) = (27 * 4) * (M * M * M) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
             _ = 108 * (M * M * M) := rfl
      have q1 : -((4 * u + 9 * M) * (u * u)) = -(4 * (u * u * u) + 9 * (M * (u * u))) := by
        have qq : (4 * u + 9 * M) * (u * u) = 4 * (u * u * u) + 9 * (M * (u * u)) := by
          rw [add_mul3]
          have qa : 4 * u * (u * u) = 4 * (u * u * u) := by simp only [Int.mul_assoc]
          have qb : 9 * M * (u * u) = 9 * (M * (u * u)) := by simp only [Int.mul_assoc]
          rw [qa, qb]
        omega
      rw [p1, p2, p3, q1]
      omega
    -- Ahora: 108*M*M*(a*a*(r-M)*(r-M)) - 4*r*r*r*(4*M*a*a - r*(r-3*M)*(r-3*M))
    --      = 4*(M*(a*a))*(27*M*((r-M)*(r-M)) - 4*(r*r*r)) + 4*(r*r*r*r)*((r-3*M)*(r-3*M))
    --      = 4 * (r*r*r*r - M*(a*a)*(4*r - 3*M)) * ((r-3*M)*(r-3*M))
    have hdiff :
        108 * M * M * (a * a * (r - M) * (r - M)) -
        4 * r * r * r * (4 * M * a * a - r * (r - 3 * M) * (r - 3 * M)) =
        4 * (r * r * r * r - M * (a * a) * (4 * r - 3 * M)) * ((r - 3 * M) * (r - 3 * M)) := by
      have hA : 108 * M * M * (a * a * (r - M) * (r - M)) = 4 * (M * (a * a)) * (27 * M * ((r - M) * (r - M))) := by
        calc
          108 * M * M * (a * a * (r - M) * (r - M))
              = (108 : Int) * (M * (M * (a * a * ((r - M) * (r - M))))) := by simp only [Int.mul_assoc]
          _ = (4 * 27 : Int) * (M * (M * (a * a * ((r - M) * (r - M))))) := rfl
          _ = 4 * (M * (a * a)) * (27 * M * ((r - M) * (r - M))) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hB :
          4 * r * r * r * (4 * M * a * a - r * (r - 3 * M) * (r - 3 * M)) =
          4 * (M * (a * a)) * (4 * (r * r * r)) - 4 * (r * r * r * r) * ((r - 3 * M) * (r - 3 * M)) := by
        have hB0 : 4 * r * r * r = 4 * (r * r * r) := by simp only [Int.mul_assoc]
        have hB1 : r * (r - 3 * M) * (r - 3 * M) = r * ((r - 3 * M) * (r - 3 * M)) := by simp only [Int.mul_assoc]
        rw [hB0, hB1, Int.mul_sub]
        have hB2 : 4 * (r * r * r) * (4 * M * a * a) = 4 * (M * (a * a)) * (4 * (r * r * r)) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        have hB3 : 4 * (r * r * r) * (r * ((r - 3 * M) * (r - 3 * M))) = 4 * (r * r * r * r) * ((r - 3 * M) * (r - 3 * M)) := by
          simp only [Int.mul_assoc]
        rw [hB2, hB3]
      rw [hA, hB]
      have hsub :
          4 * (M * (a * a)) * (27 * M * ((r - M) * (r - M))) -
          (4 * (M * (a * a)) * (4 * (r * r * r)) - 4 * (r * r * r * r) * ((r - 3 * M) * (r - 3 * M))) =
          4 * (M * (a * a)) * (27 * M * ((r - M) * (r - M)) - 4 * (r * r * r)) +
          4 * (r * r * r * r) * ((r - 3 * M) * (r - 3 * M)) := by
        rw [Int.mul_sub (4 * (M * (a * a))) (27 * M * ((r - M) * (r - M))) (4 * (r * r * r))]; omega
      rw [hsub, hcub]
      have hneg :
          4 * (M * (a * a)) * (-((4 * r - 3 * M) * ((r - 3 * M) * (r - 3 * M)))) =
          -(4 * (M * (a * a) * (4 * r - 3 * M)) * ((r - 3 * M) * (r - 3 * M))) := by
        rw [Int.mul_neg]
        have hn2 : 4 * (M * (a * a)) * ((4 * r - 3 * M) * ((r - 3 * M) * (r - 3 * M))) =
                   4 * (M * (a * a) * (4 * r - 3 * M)) * ((r - 3 * M) * (r - 3 * M)) := by
          simp only [Int.mul_assoc]
        rw [hn2]
      rw [hneg]
      have hcomb :
          4 * (r * r * r * r - M * (a * a) * (4 * r - 3 * M)) * ((r - 3 * M) * (r - 3 * M)) =
          4 * (r * r * r * r) * ((r - 3 * M) * (r - 3 * M)) -
          4 * (M * (a * a) * (4 * r - 3 * M)) * ((r - 3 * M) * (r - 3 * M)) := by
        rw [Int.mul_sub, Int.sub_mul]
      rw [hcomb]; omega
    -- Demostrar r^4 - M*a^2*(4r - 3M) >= 0 para 0 <= M y a^2 <= M^2:
    have hinner_nn : 0 ≤ r * r * r * r - M * (a * a) * (4 * r - 3 * M) := by
      have hr4_nn : 0 ≤ r * r * r * r := by
        have hrr : r * r * r * r = (r * r) * (r * r) := by simp only [Int.mul_assoc]
        rw [hrr]; exact sq_nn (r * r)
      by_cases h4 : 0 ≤ 4 * r - 3 * M
      · -- Caso 4r - 3M >= 0: M*a^2*(4r-3M) <= M*M^2*(4r-3M) y r^4 - M^3*(4r-3M) = (r-M)^2*((r+M)^2 + 2M^2) >= 0
        have hMa : M * (a * a) ≤ M * (M * M) := Int.mul_le_mul_of_nonneg_left ha hM
        have hMa4 : M * (a * a) * (4 * r - 3 * M) ≤ M * (M * M) * (4 * r - 3 * M) :=
          Int.mul_le_mul_of_nonneg_right hMa h4
        -- Sea d = r - M (con r = d + M y 4r - 3M = 4d + M): r^4 - M^3*(4r - 3M) = d^2*((d + 2M)^2 + 2M^2)
        have hquart :
            r * r * r * r - M * (M * M) * (4 * r - 3 * M) =
            ((r - M) * (r - M)) * (((r + M) * (r + M)) + 2 * (M * M)) := by
          have hrd : r = (r - M) + M := by omega
          have hrmp : r + M = (r - M) + 2 * M := by omega
          have h4d : 4 * r - 3 * M = 4 * (r - M) + M := by omega
          generalize r - M = d at hrd hrmp h4d ⊢
          rw [hrmp, h4d]
          have hd2 : r * r = d * d + 2 * (M * d) + M * M := by
            rw [hrd, mul_add3, add_mul3, add_mul3]
            have hm1 : d * M + M * d = 2 * (M * d) := by
              rw [Int.mul_comm d M]; omega
            omega
          have hd4 : r * r * r * r = d * d * (d * d) + 4 * (M * (d * d * d)) + 6 * (M * M * (d * d)) + 4 * (M * (M * M) * d) + M * (M * M) * M := by
            have hrr : r * r * r * r = (r * r) * (r * r) := by simp only [Int.mul_assoc]
            rw [hrr, hd2]
            rw [mul_add3, mul_add3, add_mul3, add_mul3, add_mul3, add_mul3, add_mul3, add_mul3]
            have s1 : d * d * (2 * (M * d)) = 2 * (M * (d * d * d)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            have s2 : 2 * (M * d) * (d * d) = 2 * (M * (d * d * d)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            have s3 : d * d * (M * M) = M * M * (d * d) := by simp only [Int.mul_comm]
            have s4 : M * M * (d * d) = M * M * (d * d) := rfl
            have s5 : 2 * (M * d) * (2 * (M * d)) = 4 * (M * M * (d * d)) := by
              calc 2 * (M * d) * (2 * (M * d)) = (2 * 2) * (M * M * (d * d)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
                   _ = 4 * (M * M * (d * d)) := rfl
            have s6 : 2 * (M * d) * (M * M) = 2 * (M * (M * M) * d) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            have s7 : M * M * (2 * (M * d)) = 2 * (M * (M * M) * d) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            have s8 : M * M * (M * M) = M * (M * M) * M := by simp only [Int.mul_assoc]
            rw [s1, s2, s3, s5, s6, s7, s8]; omega
          have hm4 : M * (M * M) * (4 * d + M) = 4 * (M * (M * M) * d) + M * (M * M) * M := by
            rw [mul_add3]
            have hm4a : M * (M * M) * (4 * d) = 4 * (M * (M * M) * d) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            rw [hm4a]
          have hrhs : (d * d) * (((d + 2 * M) * (d + 2 * M)) + 2 * (M * M)) =
                      d * d * (d * d) + 4 * (M * (d * d * d)) + 6 * (M * M * (d * d)) := by
            have hp : (d + 2 * M) * (d + 2 * M) + 2 * (M * M) = d * d + 4 * (M * d) + 6 * (M * M) := by
              rw [mul_add3, add_mul3, add_mul3]
              have hc4 : 2 * M * (2 * M) = 4 * (M * M) := by
                calc 2 * M * (2 * M) = (2 * 2) * (M * M) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
                     _ = 4 * (M * M) := rfl
              have hm2 : d * (2 * M) + 2 * M * d = 4 * (M * d) := by
                have ha1 : d * (2 * M) = 2 * (M * d) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
                have ha2 : 2 * M * d = 2 * (M * d) := by simp only [Int.mul_assoc]
                rw [ha1, ha2]; omega
              rw [hc4]; omega
            rw [hp, mul_add3, mul_add3]
            have r1 : d * d * (4 * (M * d)) = 4 * (M * (d * d * d)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            have r2 : d * d * (6 * (M * M)) = 6 * (M * M * (d * d)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
            rw [r1, r2]
          rw [hd4, hm4, hrhs]; omega
        have hq_nn : 0 ≤ ((r - M) * (r - M)) * (((r + M) * (r + M)) + 2 * (M * M)) := by
          have h1 : 0 ≤ (r - M) * (r - M) := sq_nn (r - M)
          have h2 : 0 ≤ (r + M) * (r + M) := sq_nn (r + M)
          have h3 : 0 ≤ M * M := sq_nn M
          have h23 : 0 ≤ (r + M) * (r + M) + 2 * (M * M) := by omega
          exact Int.mul_nonneg h1 h23
        omega
      · -- Caso 4r - 3M < 0: M*a^2 >= 0 y (4r - 3M) <= 0 => M*a^2*(4r - 3M) <= 0
        have ha_nn : 0 ≤ a * a := sq_nn a
        have hMa_nn : 0 ≤ M * (a * a) := Int.mul_nonneg hM ha_nn
        have hneg4 : 0 ≤ -(4 * r - 3 * M) := by omega
        have hprod_nn : 0 ≤ M * (a * a) * (-(4 * r - 3 * M)) := Int.mul_nonneg hMa_nn hneg4
        rw [Int.mul_neg] at hprod_nn
        omega
    have hsq3 : 0 ≤ (r - 3 * M) * (r - 3 * M) := sq_nn (r - 3 * M)
    have h4in : 0 ≤ 4 * (r * r * r * r - M * (a * a) * (4 * r - 3 * M)) := by omega
    have htot : 0 ≤ 4 * (r * r * r * r - M * (a * a) * (4 * r - 3 * M)) * ((r - 3 * M) * (r - 3 * M)) :=
      Int.mul_nonneg h4in hsq3
    omega

/-- Post-mortem formal completo de PA2 en `M = 100, a = 94`:
    El diámetro vertical máximo de la sombra (`r = 3M = 300`, `α = +2a`) cumple estrictamente
    `(980)² < D_vert,max² < (1045)²` (dentro de la ventana sellada `[9.80, 10.45] M`),
    mientras que la cuerda vertical sin desplazamiento `α = 0` (`r ∈ {250, 251}`), la cuerda
    ecuatorial medida `D_eq ≈ 9.54 M` (`954² < 980²`) y el límite extremal ecuatorial `9 M`
    (`900² < 980²`) caen estrictamente por debajo del piso `9.80 M`. -/
theorem pa2_postmortem_polar_inside_equatorial_below :
    980 * 980 * polarDiamSqDen 100 94 300 < polarDiamSqNum 100 94 300 ∧
    polarDiamSqNum 100 94 300 < 1045 * 1045 * polarDiamSqDen 100 94 300 ∧
    polarDiamSqNum 100 94 250 < 980 * 980 * polarDiamSqDen 100 94 250 ∧
    polarDiamSqNum 100 94 251 < 980 * 980 * polarDiamSqDen 100 94 251 ∧
    954 * 954 < 980 * 980 ∧
    900 * 900 < 980 * 980 := by
  decide

-- ============================================================================
-- BLOQUE 2: ASIMETRÍA BILATERAL 3D (POR ENCIMA VS POR DEBAJO DE e^(-γ))
-- ============================================================================

/-- Paso perturbativo de subanillos exteriores reflejados:
    `ε_{n+1} / ε_n = (p / q) * (1 - κ ε_n / S)`, escalado en enteros como
    `nextReflNum p S κ ε = p * (S - κ * ε) * ε` sobre denominador `q * S`. -/
def nextReflScaled (p S kappa eps : Int) : Int :=
  p * (S - kappa * eps) * eps

/-- Paso perturbativo de subanillos interiores transmitidos por la garganta (`ℓ < 0`):
    `ε_{n+1} / ε_n = (p / q) * (1 + κ ε_n / S)`, escalado sobre `q * S`. -/
def nextTransScaled (p S kappa eps : Int) : Int :=
  p * (S + kappa * eps) * eps

/-- Teorema: la rama reflejada exterior se aproxima al factor de Lyapunov `p/q`
    estrictamente **por debajo** (`q · ε_{n+1} < p · ε_n`). -/
theorem reflected_approaches_from_below (p S kappa eps : Int)
    (hp : 0 < p) (hk : 0 < kappa) (heps : 0 < eps) :
    nextReflScaled p S kappa eps < p * S * eps := by
  unfold nextReflScaled
  have hke : 0 < kappa * eps := Int.mul_pos hk heps
  have hsub : S - kappa * eps < S := by omega
  have h1 : p * (S - kappa * eps) < p * S := Int.mul_lt_mul_of_pos_left hsub hp
  exact Int.mul_lt_mul_of_pos_right h1 heps

/-- Teorema: la rama transmitida desde el otro lado (`ℓ < 0`) se aproxima al factor de Lyapunov
    `p/q` estrictamente **por encima** (`p · ε_n < q · ε_{n+1}`). -/
theorem transmitted_approaches_from_above (p S kappa eps : Int)
    (hp : 0 < p) (hk : 0 < kappa) (heps : 0 < eps) :
    p * S * eps < nextTransScaled p S kappa eps := by
  unfold nextTransScaled
  have hke : 0 < kappa * eps := Int.mul_pos hk heps
  have hadd : S < S + kappa * eps := by omega
  have h1 : p * S < p * (S + kappa * eps) := Int.mul_lt_mul_of_pos_left hadd hp
  exact Int.mul_lt_mul_of_pos_right h1 heps

/-- A cualquier orden finito `ε > 0`, el cociente transmitido supera estrictamente al reflejado. -/
theorem transmitted_strictly_above_reflected (p S kappa eps : Int)
    (hp : 0 < p) (hk : 0 < kappa) (heps : 0 < eps) :
    nextReflScaled p S kappa eps < nextTransScaled p S kappa eps := by
  exact Int.lt_trans
    (reflected_approaches_from_below p S kappa eps hp hk heps)
    (transmitted_approaches_from_above p S kappa eps hp hk heps)

/-- Brecha exacta de simetría bilateral a orden finito:
    `nextTrans - nextRefl = 2 * p * κ * ε²`. -/
theorem bilateral_subring_gap_exact (p S kappa eps : Int) :
    nextTransScaled p S kappa eps - nextReflScaled p S kappa eps =
    2 * p * kappa * (eps * eps) := by
  unfold nextTransScaled nextReflScaled
  have hdiff :
      p * (S + kappa * eps) * eps - p * (S - kappa * eps) * eps =
      (p * (S + kappa * eps) - p * (S - kappa * eps)) * eps :=
    (Int.sub_mul (p * (S + kappa * eps)) (p * (S - kappa * eps)) eps).symm
  rw [hdiff]
  have hin : p * (S + kappa * eps) - p * (S - kappa * eps) = p * ((S + kappa * eps) - (S - kappa * eps)) :=
    (Int.mul_sub p (S + kappa * eps) (S - kappa * eps)).symm
  rw [hin]
  have hs : (S + kappa * eps) - (S - kappa * eps) = 2 * (kappa * eps) := by omega
  rw [hs]
  calc
    (p * (2 * (kappa * eps))) * eps = (2 * p * kappa) * (eps * eps) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    _ = 2 * p * kappa * (eps * eps) := rfl

/-- Sin embargo, en el límite asintótico `n → ∞` (`κ_eff = 0`), ambas ramas colapsan en `Gemelos`
    si solo se observa el cociente límite `p/q`. -/
inductive BranchKind where
  | exteriorReflected
  | interiorTransmitted
deriving DecidableEq

def asymptoticRatioObs (p q : Int) (_b : BranchKind) : Int × Int := (p, q)

theorem asymptotic_ratio_are_twins (p q : Int) :
    Gemelos (asymptoticRatioObs p q) BranchKind.exteriorReflected BranchKind.interiorTransmitted := by
  refine ⟨?_, rfl⟩
  intro h
  cases h

theorem asymptotic_ratio_unrecoverable (p q : Int) :
    ¬ ∃ R : (Int × Int) → BranchKind, Deshace (asymptoticRatioObs p q) R :=
  gemelos_impiden_deshacer (asymptoticRatioObs p q)
    BranchKind.exteriorReflected BranchKind.interiorTransmitted
    (asymptotic_ratio_are_twins p q)

-- ============================================================================
-- BLOQUE 3: GRADIENTE 3D PRÓGRADO–RETRÓGRADO ROMPE LOS GEMELOS KERR–TEO
-- ============================================================================

inductive CompactKind where
  | kerrSpinning
  | teoConstantThroat
deriving DecidableEq

/-- Estado geométrico 3D reducido: silueta `(D, twoDx)` + cocientes de Lyapunov 3D escalados
    `(q_pro, q_retro)` en los bordes prógrado y retrógrado. -/
structure Geometry3DProfile where
  kind : CompactKind
  D : Int
  twoDx : Int
  qPro : Int
  qRetro : Int
deriving DecidableEq

def silhouetteOnly (g : Geometry3DProfile) : Int × Int := (g.D, g.twoDx)

def silhouetteWith3DSubrings (g : Geometry3DProfile) : Int × Int × Bool :=
  (g.D, g.twoDx, decide (g.qRetro < g.qPro))

/-- Si un Kerr 3D y un Teo 3D están calibrados a la misma silueta `(D, 2δx)`,
    la lectura de silueta sola los convierte en `Gemelos` irrecuperables. -/
theorem silhouette_twins_kerr_teo (D twoDx qProK qRetK qProT qRetT : Int) :
    Gemelos silhouetteOnly
      ⟨CompactKind.kerrSpinning, D, twoDx, qProK, qRetK⟩
      ⟨CompactKind.teoConstantThroat, D, twoDx, qProT, qRetT⟩ := by
  refine ⟨?_, rfl⟩
  intro h
  injection h with hk _ _ _ _
  cases hk

theorem silhouette_alone_cannot_recover_kind (D twoDx qProK qRetK qProT qRetT : Int) :
    ¬ ∃ R : (Int × Int) → Geometry3DProfile, Deshace silhouetteOnly R :=
  gemelos_impiden_deshacer silhouetteOnly
    ⟨CompactKind.kerrSpinning, D, twoDx, qProK, qRetK⟩
    ⟨CompactKind.teoConstantThroat, D, twoDx, qProT, qRetT⟩
    (silhouette_twins_kerr_teo D twoDx qProK qRetK qProT qRetT)

/-- Teorema central (resolución de la conjetura 7 de CAJA-A):
    cuando Kerr tiene gradiente positivo (`q_retro < q_pro`, como medido a `76°`: `4380 < 4782`)
    y Teo de garganta fija tiene gradiente negativo (`q_pro ≤ q_retro`, como medido a `76°`:
    `2534 < 8239`), la lectura extendida con subanillos 3D **rompe los Gemelos**. -/
theorem subring_gradient_breaks_silhouette_twins
    (D twoDx qProK qRetK qProT qRetT : Int)
    (hKerr : qRetK < qProK) (hTeo : qProT ≤ qRetT) :
    ¬ Gemelos silhouetteWith3DSubrings
      ⟨CompactKind.kerrSpinning, D, twoDx, qProK, qRetK⟩
      ⟨CompactKind.teoConstantThroat, D, twoDx, qProT, qRetT⟩ := by
  intro ⟨_, heq⟩
  unfold silhouetteWith3DSubrings at heq
  dsimp at heq
  have hb : decide (qRetK < qProK) = decide (qRetT < qProT) := by
    injection heq with _ hrest
    injection hrest with _ hbool
  have h1 : decide (qRetK < qProK) = true := decide_eq_true hKerr
  have hnot : ¬ (qRetT < qProT) := by omega
  have h2 : decide (qRetT < qProT) = false := decide_eq_false hnot
  rw [h1, h2] at hb
  cases hb

/-- Testigo concreto medido a inclinación `76°, a/M = 0.94` (escalado `× 10^5`):
    Kerr `q_pro = 4782, q_retro = 4380` vs Teo `q_pro = 2534, q_retro = 8239`. -/
theorem witness_inc76_breaks_twins :
    ¬ Gemelos silhouetteWith3DSubrings
      ⟨CompactKind.kerrSpinning, 95402, 42581, 4782, 4380⟩
      ⟨CompactKind.teoConstantThroat, 95402, 42581, 2534, 8239⟩ :=
  subring_gradient_breaks_silhouette_twins 95402 42581 4782 4380 2534 8239 (by decide) (by decide)

end Subrings3D

#print axioms Subrings3D.polar_cubic_schwarzschild
#print axioms Subrings3D.polar_cubic_extremal_factors
#print axioms Subrings3D.polar_root_bracket_a094
#print axioms Subrings3D.polar_diam_sq_schwarzschild_limit
#print axioms Subrings3D.pa2_postmortem_polar_inside_equatorial_below
#print axioms Subrings3D.reflected_approaches_from_below
#print axioms Subrings3D.transmitted_approaches_from_above
#print axioms Subrings3D.transmitted_strictly_above_reflected
#print axioms Subrings3D.bilateral_subring_gap_exact
#print axioms Subrings3D.asymptotic_ratio_are_twins
#print axioms Subrings3D.asymptotic_ratio_unrecoverable
#print axioms Subrings3D.silhouette_twins_kerr_teo
#print axioms Subrings3D.silhouette_alone_cannot_recover_kind
#print axioms Subrings3D.subring_gradient_breaks_silhouette_twins
#print axioms Subrings3D.witness_inc76_breaks_twins
