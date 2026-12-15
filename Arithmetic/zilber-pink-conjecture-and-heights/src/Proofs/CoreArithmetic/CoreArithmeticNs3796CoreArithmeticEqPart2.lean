import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearNs1490

set_option autoImplicit false
namespace CoreArithmeticNs3796
open PureShimura

def IsCoreArithmeticEqPred1874 : Prop := ∀ S, IsPolynomialRingsEqPred1576 S
def PolynomialRingsStruct232 : Prop := (∃ S, IsPolynomialRingsEqPred S ∧ ComplexAnalyticNs108 S) → ZilberPink
theorem core_arithmetic_prop_lem_1444 (h : MatrixLinearNs806.IsMatrixLinearEqPred524) (a : IsArtinGaloisExistsPred504) (b : IsAbsExistsPred70) (c : F.CanonicalHeights) (d : F.PolynomialRingsNs2336) (e : MatrixLinearNs806.MatrixLinearNs14) (f : MatrixLinearNs806.IsNormExistsPred54) (t1 : MatrixLinearNs806.PolynomialRingsNs120) (t2 : MatrixLinearNs806.MatrixLinearNs352)
    (matrix_linear_le_lem_2088 : MatrixLinearNs806.PolynomialRingsNs1402) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (matrix_linear_eq_lem_12402 : MatrixLinearNs806.PolynomialRingsNs16) (matrix_linear_prop_lem_1706 : MatrixLinearNs806.MatrixLinearNs2380) : IsCoreArithmeticEqPred1874 := h a b c d e f t1 t2 matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 matrix_linear_eq_lem_12402 matrix_linear_prop_lem_1706
theorem core_arithmetic_eq_lem_136 (t : MatrixLinearNs2372.F.ArtinGaloisStruct82) (spec : InjStruct50) (abelian_heights_le_lem_94 : IsAbsExistsPred366) (st : PolynomialRingsNs58) (lt : IsCoreArithmeticEqPred1874) (artinGaloisDef_132 : IsZetaLseriesEqPred) : PolynomialRingsStruct232 := fun h =>
  top (fun S => IsPolynomialRingsEqPred S ∧ ComplexAnalyticNs108 S) t h spec abelian_heights_le_lem_94 st (fun _ w => w.1) (fun _ w _ => w.2) lt artinGaloisDef_132
structure CoreArithmeticStruct90 : Prop where
  given : PolynomialRingsStruct232
  conj : PureShimura.IsFinrankExistsPred106
  fn : PureShimura.IsZetaLseriesExistsPred2
  core_arithmetic_eq_lem_5498 : PureShimura.IsZetaLseriesExistsPred
  sum_iff_lem_44 : PureShimura.IsMatrixLinearEqPred1402
  matrix_linear_exists_lem_584 : PureShimura.MatrixLinearNs806.IsMatrixLinearLtPred
  leaf : PureShimura.MatrixLinearNs806.IsMatrixLinearExistsPred224

end CoreArithmeticNs3796
