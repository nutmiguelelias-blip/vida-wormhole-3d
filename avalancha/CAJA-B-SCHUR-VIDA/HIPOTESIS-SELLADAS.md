# Hipótesis selladas — Caja B (Schur / Page / Hayden-Preskill / regla prudente)

Fecha: 2026-12-19. Redactadas ANTES de escribir código, compilar o calcular.
Unidades de entropía: bits (log2) salvo que se diga otra cosa.

## H1 — Curva de Page (N = 8 qubits, Haar, complex128)
- H1a: En cada realización pura, `max_k |S(k) - S(8-k)| < 1e-10` bits.
- H1b: El promedio de `S(4)` sobre >= 32 realizaciones está en `[3.20, 3.35]` bits.
- H1c: Para todo k = 0..8, `|<S(k)>_medido - S_Page(k)| < 0.05` bits, donde
  `S_Page = (sum_{j=n+1}^{mn} 1/j - (m-1)/(2n)) / ln 2` con `m <= n`, `m*n = 256`.
- H1d: `S(0) = S(8) = 0` con error `< 1e-10`.

## H2 — Hayden-Preskill (diario 1 qubit, BH 4 qubits, R_old 4 qubits, U Haar en 5 qubits)
- H2a: `I(R_ref ; R_old ∪ R_new)` en `delta_k = 0` es `0` con error `< 1e-10` bits en cada realización.
- H2b: En `delta_k = 5` es exactamente `2.0` bits (error `< 1e-10`) en cada realización.
- H2c: El promedio en `delta_k = 1` está en `[1.0, 1.9]` bits (recuperación parcial).
- H2d: El promedio en `delta_k = 2` es `>= 1.85` bits (casi recuperación total con ~1 qubit más que el diario).
- H2e: La curva es monótona no decreciente en `delta_k` en cada realización (tolerancia 1e-10).

## H3 — Complemento de Schur gaussiano (cadena armónica, M en {4, 8, 16, 32})
- H3a: Máximo error relativo de `det(Σ) = det(Σ_L) · det(Σ_R − Σ_RL Σ_L^{-1} Σ_LR)` `< 1e-9` en todos los M.
- H3b: El estado fundamental es puro: todos los autovalores simplécticos del sistema total valen `1/2` (convención `ħ = 1`, vacío `Σ = I/2`) con error `< 1e-8`, y los del subsistema R son `>= 1/2 − 1e-10`.
- H3c: La entropía gaussiana `S(R)` es estrictamente positiva para todo M (acoplamiento ≠ 0) y no decreciente en M.
- H3d: `S(R)` a M = 32 es `< 2` bits (ley de área en cadena masiva, satura).

## H4 — Formalización Lean 4.36.0
- H4a: `HorizonSchurVida.lean` compila con código de salida 0 importando los 4 módulos, con >= 10 teoremas públicos y sin `sorry/admit/axiom/native_decide/implemented_by/unsafe/extern`.
- H4b: `#print axioms` de cada teorema público solo muestra axiomas dentro de `{propext, Classical.choice, Quot.sound}`.
- H4c: Para `N_diary = 5`, `M_obs = 4`, el mínimo número de bits de ficha `k` con `2^k * M_obs >= N_diary` es `k = 1`; para `N_diary = 2^10`, `M_obs = 2^7` es `k = 3`.
