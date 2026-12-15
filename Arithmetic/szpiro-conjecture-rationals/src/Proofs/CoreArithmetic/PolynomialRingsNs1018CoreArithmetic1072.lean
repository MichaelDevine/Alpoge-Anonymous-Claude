import Proofs.PolynomialRings.PolynomialRingsNs1018PolynomialRingsNs10
import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmetic1198

namespace Arithmetic2.ConstantTuple.PolynomialRingsNs1018

@[reducible] def coreArithmeticDef_1072 (a : ℕ) : PolynomialRingsNs10 where
  sz := CoreArithmeticNs128.coreArithmeticDef_2322 a
  matrix_linear_mem_of_mvpoly_poly_lem_134 k := by
    have h : (2 * k + 2) ^ 8 ≤ CoreArithmeticNs128.coreArithmeticDef_2322 a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  measurableDef_6 d n M := min (PolynomialRingsNs1992.abelianHeightsDef_770 d n M) (mvpolyPolyDef_666 d n M)
  core_arithmetic_le_lem_3716 _ _ _ := min_le_right _ _

def CardStruct22 : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @ConvexMeasureConeNs24 (coreArithmeticDef_1072 a) ι κ φ _ _ _ n s k

end Arithmetic2.ConstantTuple.PolynomialRingsNs1018
