import Proofs.MatrixLinear.TopMatrixEq772
import Proofs.CoreArithmetic.CoreArithmeticNs1856CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1080ProdExists4
import Proofs.MatrixLinear.MatrixLinearNs1186MatrixLinearMvpoly
import Proofs.CoreArithmetic.CoreArithmeticNs2720SchemesCurvesNs36

set_option autoImplicit false
namespace CoreArithmeticNs192.CoreArithmeticNs228
open MatrixLinearNs2372 CoreArithmeticNs2720

theorem abs_exists_lem : Top.SchemesCurvesNs450 := by
  refine ⟨core_arithmetic_eq_lem_24544 ⟨⟩, core_arithmetic_eq_lem_3062 ⟨⟩, core_arithmetic_eq_lem_22408 ⟨⟩, core_arithmetic_eq_lem_7694 ⟨⟩, core_arithmetic_eq_lem_9818 ⟨⟩, core_arithmetic_eq_lem_6464 ⟨⟩, core_arithmetic_eq_lem_6940 ⟨⟩, core_arithmetic_eq_lem_3366 ⟨⟩, core_arithmetic_eq_lem_1064 ⟨⟩,
    core_arithmetic_eq_lem_14176 ⟨⟩, core_arithmetic_eq_lem_5948 ⟨⟩, core_arithmetic_eq_lem_10630 ⟨⟩, fun g => ?_⟩
  obtain ⟨c, hc, h_step_hyp_26672⟩ := core_arithmetic_eq_lem_9722 ⟨⟩ g
  obtain ⟨M₀, h₀, h⟩ := ((((core_arithmetic_eq_lem_5212 ⟨⟩ g).core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_11316 ⟨⟩ g)).core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_14412 ⟨⟩ g)).core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_14772 ⟨⟩ g c hc)).core_arithmetic_eq_lem_264
    (core_arithmetic_eq_lem_16504 ⟨⟩ g)
  refine ⟨M₀, h₀, fun M m1 log_sum_prod_exists_lem => ?_⟩
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, c', k, hk⟩ := h M m1 log_sum_prod_exists_lem
  have hs := core_arithmetic_eq_lem_2060 ⟨⟩ g _ 𝒯 l ga
  have hm := core_arithmetic_eq_lem_16588 ⟨⟩ g _ 𝒯 l
  refine ⟨𝒯, l, (core_arithmetic_eq_lem_23154 ⟨⟩ _ _ _ _ _ hm).1, (core_arithmetic_eq_lem_24954 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs).1,
    core_arithmetic_eq_lem_10212 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs ⟨c', k, fun d p hp hd => ?_⟩ (core_arithmetic_eq_lem_23206 ⟨⟩ g _ 𝒯 c l as hc h_step_hyp_26672 co)⟩
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
  exact ⟨n, h4, (((core_arithmetic_eq_lem_1064 ⟨⟩ g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

theorem derivDef_8 : MatrixLinearNs1080 := MatrixLinearNs1080.derivDef_8 (core_arithmetic_eq_lem_9722 ⟨⟩) (core_arithmetic_eq_lem_20406 ⟨⟩) (core_arithmetic_eq_lem_3062 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) (core_arithmetic_eq_lem_22260 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) (core_arithmetic_eq_lem_9818 ⟨⟩)

theorem core_arithmetic_prop_lem_3326 (separable_eq_lem_16 : CoreArithmeticNs1006) (matrix_linear_le_of_mvpoly_poly_lem_2 : MatrixLinearNs698) (matrix_linear_eq_lem_692 : MatrixLinearNs672) (norm_integral_eq_of_measurable_lem : MatrixLinearNs2598) : Quantitative :=
  Top.matrix_linear_prop_lem_2282 abs_exists_lem derivDef_8 matrix_linear_eq_lem_692 norm_integral_eq_of_measurable_lem (CoreArithmeticNs2082.mvpoly_poly_mem_lem_44 abs_exists_lem.l1 abs_exists_lem.val_fld_5530 (core_arithmetic_eq_lem_10422 ⟨⟩) separable_eq_lem_16 matrix_linear_le_of_mvpoly_poly_lem_2 matrix_linear_eq_lem_692 norm_integral_eq_of_measurable_lem) (MatrixLinearNs1186.matrix_linear_prop_of_mvpoly_poly_lem_2 abs_exists_lem.l1) (CoreArithmeticNs1856.core_arithmetic_eq_lem_3794 abs_exists_lem.n1)

end CoreArithmeticNs192.CoreArithmeticNs228
