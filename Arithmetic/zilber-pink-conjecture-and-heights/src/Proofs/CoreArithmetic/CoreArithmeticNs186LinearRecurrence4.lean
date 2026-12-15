import Proofs.CombinatoricsGraph.UCombinatoricsGraphEq
import Proofs.CoreArithmetic.UCoreArithmeticEq
import Proofs.PolynomialRings.UPolynomialRingsLePart2
import Proofs.CoreArithmetic.UTensorPower
import Proofs.CoreArithmetic.UPrime258
import Proofs.MatrixLinear.CoreArithmeticNs16MatrixLinear1570
import Proofs.PolynomialRings.CoreArithmeticNs16PolynomialRings954
import Proofs.ArtinGalois.CoreArithmeticNs16MatrixEq668
import Proofs.ArtinGalois.CoreArithmeticNs16AbsLe2066
import Proofs.MatrixLinear.PolynomialRingsNs1360PolynomialRingsNs1928
import Proofs.MatrixLinear.PolynomialRingsNs1360PolynomialRingsEq
import Proofs.CoreArithmetic.GPolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.PolynomialRings.PolynomialRingsNs1070PolynomialRingsLe
import Proofs.CombinatoricsGraph.MatrixLinearNs1568MatrixEq2602
import Proofs.CombinatoricsGraph.ArtinGaloisNs2082MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs2644DerivNormIntegral
import Proofs.CoreArithmetic.CoreArithmeticNs186Abs12

set_option autoImplicit false
namespace PureShimuraBounds.U.CoreArithmeticNs186
open CoreArithmeticNs2088 PureShimuraBounds.K
variable (o : SchemesCurvesNs36)
include o

theorem linearRecurrenceDef_4 : PureShimura.MatrixLinearNs2538.ConvexMeasureNs1330 :=
  ⟨core_arithmetic_eq_lem_14176 o, core_arithmetic_eq_lem_18268 o, core_arithmetic_eq_lem_23308 o, core_arithmetic_eq_lem_23154 o, core_arithmetic_eq_lem_10422 o, core_arithmetic_eq_lem_22122 o, core_arithmetic_eq_lem_24954 o, core_arithmetic_eq_lem_25034 o, core_arithmetic_eq_lem_14420 o,
    core_arithmetic_eq_lem_24944 o, core_arithmetic_eq_lem_3994 o, core_arithmetic_eq_lem_4154 o, core_arithmetic_eq_lem_19040 o, core_arithmetic_eq_lem_4008 o, core_arithmetic_eq_lem_5786 o, core_arithmetic_eq_lem_24172 o, core_arithmetic_eq_lem_21624 o, core_arithmetic_eq_lem_23114 o,
    core_arithmetic_eq_lem_5670 o, core_arithmetic_eq_lem_15974 o, core_arithmetic_eq_lem_21966 o, core_arithmetic_eq_lem_21466 o, core_arithmetic_eq_lem_19596 o, core_arithmetic_eq_lem_19462 o, core_arithmetic_eq_lem_16222 o, core_arithmetic_eq_lem_1330 o, core_arithmetic_eq_lem_20434 o,
    core_arithmetic_eq_lem_11280 o, core_arithmetic_eq_lem_12524 o, core_arithmetic_eq_lem_16022 o, core_arithmetic_eq_lem_22304 o, core_arithmetic_eq_lem_18500 o, core_arithmetic_eq_lem_16114 o, core_arithmetic_eq_lem_5308 o, core_arithmetic_eq_lem_18172 o,
    core_arithmetic_eq_lem_20904 o, core_arithmetic_eq_lem_12626 o⟩
omit o in
theorem polyIdealPrimeDef : CardStruct106 := PolynomialRingsNs1070.polyIdealPrimeDef K.CoreArithmeticNs186.core_arithmetic_eq_lem_19180 K.CoreArithmeticNs186.polynomialRingsDef_528 K.CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36 K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224 K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386
theorem core_arithmetic_ne_zero_lem_632 : IsPolynomialRingsEqPred560 := fun _ ok =>
  have v := linearRecurrenceDef_4 o
  have s := matrix_linear_iff_lem_1214 v.ch (core_arithmetic_eq_lem_7528 o) v.lv v.poly_prop_of_coeff_lem_4 v.matrixDef_896 (core_arithmetic_eq_lem_17924 o)
  CoreArithmeticNs1482.artin_galois_eq_lem_2994 CoreArithmeticNs1418.abs_exists_lem (core_arithmetic_eq_lem_17924 o) v.lv v.matrixDef_896 v.mvpolyPolyIdealDef_138 v.polynomial_rings_iff_lem_218 polyIdealPrimeDef K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224 K.CoreArithmeticNs186.polynomialRingsDef_528 tensorPower s (card_coeff_lt_lem (F.CoreArithmeticNs186.abs_exists_lem o) polyIdealPrimeDef K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224 K.CoreArithmeticNs186.polynomialRingsDef_528)
    (ArtinGaloisNs1764.polynomial_rings_exists_lem_382 CoreArithmeticNs1418.abs_exists_lem v.poly_prop_of_coeff_lem_4 v.matrixDef_896 v.al v.t0 v.val_fld_3436 v.val_fld_5530 s CoreArithmeticNs16.matrix_linear_iff_lem_274 (low v) CoreArithmeticNs16.abelian_heights_exists_lem_14) ok.matrixLinearDef_1292.1 (CoreArithmeticNs1482.artin_galois_eq_lem_2998 (F.CoreArithmeticNs186.coreArithmeticDef_62 o) (F.CoreArithmeticNs186.matrix_linear_exists_lem o) ok)
theorem core_arithmetic_eq_lem_2380 : ∀ F, ArtinGaloisStruct214 F → IsArtinGaloisExistsPred554 F → EffectiveBound :=
  have v := linearRecurrenceDef_4 o
  polynomial_rings_mem_lem_534 CoreArithmeticNs1418.abs_exists_lem v.lv v.spec polyIdealPrimeDef K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224 (core_arithmetic_ne_zero_lem_632 o) (CoreArithmeticNs16.artin_galois_eq_lem_2628 v.al v.lv) (polynomial_rings_eq_lem_3288 v (core_arithmetic_eq_lem_2328 o) CoreArithmeticNs1418.abs_exists_lem) 
    (primeDef_258 (B.matrix_linear_eq_lem_660 v.lv v.polynomial_rings_iff_lem_218 (B.MatrixLinearNs2644.deriv_norm_integral_le_lem v.n1 (core_arithmetic_eq_lem_5948 o) (core_arithmetic_eq_lem_10630 o) v.tensorKronecker v.p2 v.lv v.core_arithmetic_le_lem_6338 v.complex_analytic_eq_lem_634 v.al v.matrixDef_896 v.primeDef_258 v.ho v.mvpolyPolyIdealDef_138 v.polynomial_rings_iff_lem_218 v.sp
      v.poly_prop_of_coeff_lem_4) (B.ArtinGaloisNs2082.combinatorics_graph_eq_lem_5646 v.lv v.fr))) CoreArithmeticNs16.artin_galois_eq_lem_7068
theorem galois_finrank_exists_lem_2 : ∀ F, ArtinGaloisStruct214 F → IsArtinGaloisExistsPred554 F → PolynomialRingsNs24 :=
  have v := linearRecurrenceDef_4 o
  G.top v.n1 v.tensorKronecker (core_arithmetic_eq_lem_17924 o) v.lv v.complex_analytic_eq_lem_634 v.matrixDef_896 v.mvpolyPolyIdealDef_138 v.fr v.polynomial_rings_iff_lem_218 v.ho v.al K.CoreArithmeticNs186.polynomialRingsDef_528 (F.CoreArithmeticNs186.coreArithmeticDef_62 o) (F.CoreArithmeticNs186.matrix_linear_exists_lem o) PureShimura.MatrixLinearNs44.PolynomialRingsNs1360.card_le_lem_176
    PureShimura.MatrixLinearNs44.PolynomialRingsNs1360.core_arithmetic_eq_lem_7616 G.polynomial_rings_eq_lem_5700

end PureShimuraBounds.U.CoreArithmeticNs186
