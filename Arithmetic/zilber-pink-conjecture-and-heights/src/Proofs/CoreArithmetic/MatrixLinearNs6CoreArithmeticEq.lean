import Proofs.CoreArithmetic.CombinatoricsGraphNs884MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs6MatrixLinearEq
import Proofs.ConvexMeasure.MatrixLinearNs6ConvexMeasureExists
import Proofs.MatrixLinear.PolynomialRingsNs8MatrixLinearNs1060
import Proofs.MatrixLinear.SchemesCurvesNs948DerivMem10
import Proofs.CoreArithmetic.MatrixLinearNs6CoreArithmeticEqPart2
import Proofs.CoreArithmetic.ArtinGaloisNs1916MatrixLinearNs2716
import Proofs.CoreArithmetic.PolynomialRingsNs2078CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs6DetNormEq
import Proofs.CoreArithmetic.CoreArithmeticNs966ComplexAnalyticNs62
import Proofs.MatrixLinear.EqSumEq798
import Proofs.MatrixLinear.MatrixLinearNs6MatrixLt78
import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsEqPart4

set_option autoImplicit false
namespace MixedShimura.MatrixLinearNs6

theorem core_arithmetic_eq_lem_17774 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) : IsMatrixExistsPred248 :=
  have pt := MatrixLinearNs6.matrix_linear_nonempty_lem_12 a
  have b := complexAnalyticDef_134 a.l.val_fld_388
  have t := core_arithmetic_eq_lem_6820 a b pt
  have f := matrixLinearDef_1116 b a.l.val_fld_388 a.l.val_fld_5166 pt PolynomialRingsNs2078.core_arithmetic_eq_lem_19784
  artin_galois_iff_lem_538 a (CombinatoricsGraphNs884.matrix_linear_eq_lem_14106 a y) b pt (ArtinGaloisNs1916.artin_galois_eq_lem_3910 a pt t) f
    (coreArithmeticDef_42 ⟨a.G.f.val_fld_4024, a.G.f.val_fld_3636, a.l.val_fld_388, a.l.val_fld_346, a.l.val_fld_1226, a.l.val_fld_5166⟩ a.l.val_fld_3830 a.G.f.val_fld_528 a.b.hB1 a.b.val_fld_5832 a.a.val_fld_6392 b t f)
    (CoreArithmeticNs966.IsCoreArithmeticLePred4 a b pt t f PolynomialRingsNs2078.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 S.polynomial_rings_eq_lem_90) (Eq.mvpoly_poly_exists_lem_76 a b pt) (PolynomialRingsNs8.matrix_linear_eq_lem_7258 x.cone S.SchemesCurvesNs948.matrix_linear_mem_lem_714 S.polynomial_rings_eq_lem_90)
theorem core_arithmetic_eq_lem_12822 (a : CoreArithmeticStruct268) (d : IsMatrixExistsPred248) : IsCoreArithmeticIffPred18 := matrix_linear_eq_lem_9608
  (OptimalSubvarieties.PolynomialRingsNs58.matrix_linear_prop_lem_1742 a.G.f a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_1226 a.l.val_fld_5166 a.l.val_fld_3830 a.l.val_fld_1450 a.l.val_fld_5060 a.k.val_fld_4834 a.b.hB1 a.b.val_fld_284 a.b.val_fld_5832 a.b.val_fld_2890
    a.b.val_fld_5882 a.b.val_fld_6416 a.b.val_fld_5582 a.a.val_fld_6392)
  (OptimalSubvarieties.PolynomialRingsNs58.polynomial_rings_prop_lem_254 a.G.f a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_1226 a.l.val_fld_5166 a.l.val_fld_3830 a.l.val_fld_1450 a.l.val_fld_4914 a.l.val_fld_3120 a.l.val_fld_6568 a.k.val_fld_4834 a.b.hB1 a.b.val_fld_284
    a.b.val_fld_5832 a.b.val_fld_5882 a.b.val_fld_6416 a.b.val_fld_5582 a.a.val_fld_6392) d
theorem core_arithmetic_eq_lem_2508 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) : IsCoreArithmeticIffPred18 := core_arithmetic_eq_lem_12822 a (core_arithmetic_eq_lem_17774 a x y)

end MixedShimura.MatrixLinearNs6
