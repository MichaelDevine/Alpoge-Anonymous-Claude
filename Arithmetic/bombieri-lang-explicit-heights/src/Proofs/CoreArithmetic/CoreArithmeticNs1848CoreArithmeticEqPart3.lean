module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.AbelianHeights.ExplicitInequalitiesAbelianHeightsLe

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_11584 : IsCoreArithmeticEqPred1870 := by
  intro G hG _ H hH
  have hK : CoreArithmeticNs3170 (jump^[7] G) := hG.abs_le_lem_2052 7
  have hM : Lift (jump^[7] G) (jump^[7] G)^[99] := ⟨hK, fun _ => le_rfl⟩
  refine Arithmetic2.V.Bounded2.ExplicitInequalities.mvpoly_poly_exists_lem_202 _ H ⟨hK.iterate (by norm_num), fun b => ?_⟩ (finrank_lt_lem_22 _ _ hM)
  rw [← Function.iterate_mul]
  refine (hK.core_arithmetic_le_lem_926 (i := 2) (by norm_num) b).trans ?_
  have h_dvd_hyp_98 : jump^[8] G b = jump (jump^[7] G) b := by rw [Function.iterate_succ_apply']
  exact h_dvd_hyp_98 ▸ hH b

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
