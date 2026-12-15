module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
import Proofs.PolynomialRings.EffectiveFormPolynomialRingsLePart2

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_le_lem_132 : IsCoreArithmeticEqPred872 := by
  intro G hG _ G' hG'
  refine abelian_heights_eq_lem_1068 G G' ⟨hG, fun b => ?_⟩
  have h₁ : G^[99 ^ 1] b ≤ jump G b := hG.core_arithmetic_le_lem_926 (by norm_num) b
  rw [pow_one] at h₁
  exact h₁.trans ((hG.core_arithmetic_le_lem_2706 1 7 b).trans (hG' b))

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
