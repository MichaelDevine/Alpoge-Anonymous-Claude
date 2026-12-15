module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.MatrixLinear.CoreArithmeticNs3310ArtinGaloisLe

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

namespace CoreArithmeticNs3000

private theorem core_arithmetic_prop_lem_1870 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hG' : ∀ b, (jump^[8] G) b ≤ G' b) :
    Lift (jump^[3] G) G' := by
  refine ⟨hG.abs_le_lem_2052 3, fun b => ?_⟩
  have h4 : jump^[4] G = jump (jump^[3] G) := Function.iterate_succ_apply' jump 3 G
  calc (jump^[3] G)^[99] b = (jump^[3] G)^[99 ^ 1] b := by rw [pow_one]
    _ ≤ jump (jump^[3] G) b := (hG.abs_le_lem_2052 3).core_arithmetic_le_lem_926 (by   norm_num) b
    _ = jump^[4] G b := by rw [h4]
    _ ≤ jump^[4 + 4] G b := hG.core_arithmetic_le_lem_2706 4 4 b
    _ ≤ G' b := hG' b

end CoreArithmeticNs3000

theorem core_arithmetic_eq_lem_16770 : ∀ (h_step_hyp_57980 : IsCoreArithmeticEqPred2182), CoreArithmeticNs3000 := by
  intro size G hG hC G' hG'
  exact CoreArithmeticNs3310.matrix_linear_eq_lem_2592 (jump^[3] G) G' (CoreArithmeticNs3000.core_arithmetic_prop_lem_1870 hG hG')
    (size G hG hC (jump^[3] G) fun _ => le_rfl)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
