module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.MatrixLinear.CoreArithmeticNs3310ArtinGaloisLe
public import Proofs.AbelianHeights.CoreArithmeticNs3310AbelianHeightsLe

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_10884 (size : IsCoreArithmeticEqPred2182) : IsCoreArithmeticEqPred1378 := by
  intro G hG hC G' hG'
  have h3 : CoreArithmeticNs3170 (jump^[3] G) := hG.abs_le_lem_2052 3
  have h4 : CoreArithmeticNs3170 (jump^[4] G) := hG.abs_le_lem_2052 4
  have witt_subspace_eq_zero_lem_174 : CoreArithmeticNs3310.MatrixLinearNs1978 (jump^[4] G) := by
    refine CoreArithmeticNs3310.matrix_linear_eq_lem_2592 _ _ ⟨h3, fun b => ?_⟩ (size G hG hC _ fun _ => le_rfl)
    have := h3.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
    rw [pow_one, ← Function.iterate_succ_apply' jump] at this
    exact this
  refine CoreArithmeticNs3310.abelian_heights_eq_lem_646 _ _ ⟨h4, fun b => ?_⟩ witt_subspace_eq_zero_lem_174
  have := h4.core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' jump] at this
  exact this.trans ((hG.core_arithmetic_le_lem_2706 5 3 b).trans (hG' b))

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
