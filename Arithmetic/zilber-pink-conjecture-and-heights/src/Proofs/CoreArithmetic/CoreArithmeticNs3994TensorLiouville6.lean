import Proofs.CoreArithmetic.CoreArithmeticNs2164SchemesCurvesNs36
import Proofs.CoreArithmetic.TensorLiouvilleNs194CoreArithmeticEq
import Proofs.CoreArithmetic.QCoreArithmetic658

set_option autoImplicit false
namespace CoreArithmeticNs3994
open PureShimuraBounds PureShimuraBounds.J CoreArithmeticNs2164
theorem tensorLiouvilleDef_6 (h : ZetaLSeriesNs22.CoreArithmeticNs2660) {P : Prop} (k : ∀ F, (∀ i ≤ 99, ArtinGaloisStruct214 (IsCombinatoricsGraphLePred60^[i] F) ∧ IsArtinGaloisExistsPred504 (IsCombinatoricsGraphLePred60^[i] F) ∧ IsArtinGaloisExistsPred554 (IsCombinatoricsGraphLePred60^[i] F)) → P) : P :=
  have o : SchemesCurvesNs36 := ⟨h⟩
  (artin_galois_exists_lem_848 (core_arithmetic_eq_lem_1306 o)).elim fun S n => use 14 fun F e g l => k (IsCombinatoricsGraphLePred60^[900] F) fun i _ => by
    rw [← Function.iterate_add_apply]
    exact ⟨⟨⟨matrix_linear_eq_lem_1810.at g l _ (by decide) (by omega), core_arithmetic_le_lem_1236 e _ (by decide) (by omega)⟩, core_arithmetic_eq_lem_1306 o,
      (core_arithmetic_eq_lem_22376 o).at g l _ (by decide) (by omega), (core_arithmetic_eq_lem_23368 o S n).at g l _ (by decide) (by omega),
      (core_arithmetic_eq_lem_10132 o S n).at g l _ (by decide) (by omega)⟩, (core_arithmetic_eq_lem_23138 o).at g l _ (by decide) (by omega),
      (core_arithmetic_eq_lem_17824 o).at g l _ (by decide) (by omega)⟩
theorem core_arithmetic_eq_lem_54 (h : ZetaLSeriesNs22.CoreArithmeticNs2660) : RelativeForm := tensorLiouvilleDef_6 h fun _ k => TensorLiouvilleNs194.core_arithmetic_eq_lem_54 (core_arithmetic_eq_lem_15082 h) _ (k 0 (by decide)).1
theorem deriv_norm_integral_le_lem (o : CoreArithmeticNs2088.SchemesCurvesNs36) : B.CombinatoricsGraphNs734 :=
  have v := U.CoreArithmeticNs186.linearRecurrenceDef_4 o
  B.MatrixLinearNs2644.deriv_norm_integral_le_lem v.n1 (CoreArithmeticNs2088.core_arithmetic_eq_lem_5948 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_10630 o) v.tensorKronecker v.p2 v.lv v.core_arithmetic_le_lem_6338 v.complex_analytic_eq_lem_634 v.al v.matrixDef_896 v.primeDef_258 v.ho v.mvpolyPolyIdealDef_138 v.polynomial_rings_iff_lem_218 v.sp v.poly_prop_of_coeff_lem_4
theorem core_arithmetic_eq_lem_58 (h : ZetaLSeriesNs22.CoreArithmeticNs2660) : CoreArithmeticNs120 :=
  have o := core_arithmetic_eq_lem_15082 h
  tensorLiouvilleDef_6 h fun F k => Q.core_arithmetic_prop_lem_658 (CoreArithmeticNs2088.core_arithmetic_eq_lem_19040 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_4008 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_12626 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_22304 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_12524 o)
    (CoreArithmeticNs2088.core_arithmetic_eq_lem_2328 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_5308 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_16022 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_18500 o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_19462 o) (deriv_norm_integral_le_lem o) (CoreArithmeticNs2088.core_arithmetic_eq_lem_14176 o)
    (PureShimuraBounds.F.CoreArithmeticNs186.coreArithmeticDef_62 o) (PureShimuraBounds.F.CoreArithmeticNs186.matrix_linear_exists_lem o) F (k 0 (by decide)).1.matrixLinearDef_1292.1 (core_arithmetic_le_lem_3670 F ▸ (k 3 (by decide)).2.1) (core_arithmetic_le_lem_3792 F ▸ (k 4 (by decide)).1)
end CoreArithmeticNs3994
