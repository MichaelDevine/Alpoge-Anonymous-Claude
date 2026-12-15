import Proofs.CoreArithmetic.MatrixLinearNs44CombinatoricsGraph414
import Proofs.CoreArithmetic.CoreArithmeticNs432SchemesCurvesNs36

set_option autoImplicit false
namespace CoreArithmeticNs432

theorem linearRecurrenceDef_4 : PureShimura.MatrixLinearNs44.ConvexMeasureNs1330 :=
  have o : SchemesCurvesNs36 := ⟨⟩
  ⟨core_arithmetic_eq_lem_14176 o, core_arithmetic_eq_lem_18268 o, core_arithmetic_eq_lem_23308 o, core_arithmetic_eq_lem_23154 o, core_arithmetic_eq_lem_10422 o, core_arithmetic_eq_lem_22122 o, core_arithmetic_eq_lem_24954 o, core_arithmetic_eq_lem_25034 o, core_arithmetic_eq_lem_14420 o,
    core_arithmetic_eq_lem_24944 o, core_arithmetic_eq_lem_3994 o, core_arithmetic_eq_lem_4154 o, core_arithmetic_eq_lem_19040 o, core_arithmetic_eq_lem_4008 o, core_arithmetic_eq_lem_5786 o, core_arithmetic_eq_lem_24172 o, core_arithmetic_eq_lem_21624 o, core_arithmetic_eq_lem_23114 o,
    core_arithmetic_eq_lem_5670 o, core_arithmetic_eq_lem_15974 o, core_arithmetic_eq_lem_21966 o, core_arithmetic_eq_lem_21466 o, core_arithmetic_eq_lem_19596 o, core_arithmetic_eq_lem_19462 o, core_arithmetic_eq_lem_16222 o, core_arithmetic_eq_lem_1330 o, core_arithmetic_eq_lem_20434 o,
    core_arithmetic_eq_lem_11280 o, core_arithmetic_eq_lem_12524 o, core_arithmetic_eq_lem_16022 o, core_arithmetic_eq_lem_22304 o, core_arithmetic_eq_lem_18500 o, core_arithmetic_eq_lem_16114 o, core_arithmetic_eq_lem_5308 o, core_arithmetic_eq_lem_18172 o,
    core_arithmetic_eq_lem_20904 o, core_arithmetic_eq_lem_12626 o⟩
theorem artinGaloisDef_132 (h : ∀ S, PureShimura.IsPolynomialRingsEqPred S) : ∃ S, PureShimura.IsArtinGaloisEqPred1432 S := Nonempty.elim (core_arithmetic_eq_lem_7308 ⟨⟩) fun S =>
  ⟨S, core_arithmetic_eq_lem_22618 ⟨⟩ S (h S) (core_arithmetic_eq_lem_6044 ⟨⟩ S (h S)) (core_arithmetic_eq_lem_8504 ⟨⟩ S)⟩

theorem coreArithmeticDef_42 (h : ∀ S, PureShimura.IsPolynomialRingsEqPred S) : PureShimura.IsDiscrEqPred := PureShimura.MatrixLinearNs44.combinatoricsGraphDef_414 linearRecurrenceDef_4 (core_arithmetic_eq_lem_2328 ⟨⟩) (lin_indep_iff_of_mvpoly_poly_lem h) (artinGaloisDef_132 h)
theorem IsCoreArithmeticLePred4 (h : ∀ S, PureShimura.IsPolynomialRingsEqPred S) : PureShimura.IsPolynomialRingsExistsPred12 := PureShimura.MatrixLinearNs44.finiteness linearRecurrenceDef_4 (core_arithmetic_eq_lem_2328 ⟨⟩) (lin_indep_iff_of_mvpoly_poly_lem h) (artinGaloisDef_132 h)

end CoreArithmeticNs432
