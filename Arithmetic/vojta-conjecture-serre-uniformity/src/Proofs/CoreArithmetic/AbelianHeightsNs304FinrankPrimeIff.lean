module
public import Proofs.AbelianHeights.AbelianHeightsNs304FieldMatrixLinearNs2774

@[expose] public section

open Corollaries AbcStatement Matrix Real Module

namespace AbelianHeightsNs304

def IsFinrankPrimeIffPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : MatrixLinearNs718) (φ : matrixZmodDef_32 p)
  (j : K), 37 ≤ p → ι j = discrMatrixDef P.τ → CoreArithmeticNs1754 ι P.τ φ → IsCardLePred12 p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ ConvexMeasureFixedNs σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  discrFinrankLogDef_6 K ≤ 10 ^ 50 * (finrank ℚ K / core_arithmetic_ne_zero_lem_632 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j) + 10 * log p ^ 2 * (1 + matrix_linear_eq_of_mvpoly_poly_lem_274 p j)

end AbelianHeightsNs304
