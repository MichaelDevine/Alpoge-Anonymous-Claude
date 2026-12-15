module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.PolynomialRings.CoreArithmeticNs3310MvpolyPoly456
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_16226 : IsCoreArithmeticEqPred2840 := by
  intro G hG _ G' hG'
  refine CoreArithmeticNs3310.polynomial_rings_eq_lem_416 (jump^[7] G) G' ⟨hG.abs_le_lem_2052 7, fun b => ?_⟩
  have h := (hG.abs_le_lem_2052 7).core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump 7 G] at h
  exact h.trans (hG' b)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
