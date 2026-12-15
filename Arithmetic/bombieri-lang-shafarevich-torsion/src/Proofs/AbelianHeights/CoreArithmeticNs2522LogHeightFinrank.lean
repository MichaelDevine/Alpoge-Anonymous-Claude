import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix124

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Height Module

def LogHeightFinrankMatrixStruct (g N c : ℕ) : Prop := ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
  (a : V (Fin g)) y x w, MatrixLinearNs1282 Ω → PolynomialRingsRepresentsNs i y (matrixMatrixDef_44 N Ω) → PolynomialRingsRepresentsNs i x (core_arithmetic_nonempty_lem N Ω a) →
    PolynomialRingsRepresentsNs i w (tangent_2 N Ω a) → (g + 1) * logHeight x + logHeight y ≤ logHeight w + c * finrank ℚ L

def MatrixLinearAlgebraNs2 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∀ g N : ℕ, 2 * coreArithmeticDef_1530 g ≤ N → 4 ∣ N → LogHeightFinrankMatrixStruct g N (c g N)

end CoreArithmeticNs2522
