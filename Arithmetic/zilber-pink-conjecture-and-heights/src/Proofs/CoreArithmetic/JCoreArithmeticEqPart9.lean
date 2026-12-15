import Proofs.CoreArithmetic.JCombinatoricsGraphEq
import Proofs.CoreArithmetic.CoreArithmeticNs2164SchemesCurvesNs36
import Proofs.CoreArithmetic.CoreArithmeticNs186MatrixLinearExists
import Proofs.CoreArithmetic.CoreArithmeticExistsPart3
import Proofs.PolynomialRings.ArtinGaloisNs188PolynomialRingsEqPart3
import Proofs.MatrixLinear.ArtinGaloisNs188PolyTotDeg
import Proofs.MatrixLinear.MatrixLinearNs2700ArtinGaloisEq

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura CoreArithmeticNs2164
theorem core_arithmetic_eq_lem_15284 (o : SchemesCurvesNs36) : PureShimuraBounds.PolynomialRingsNs1402.IsFinrankPrimeValExistsPred :=
  PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188.IsSubmoduleIffPred
theorem core_arithmetic_eq_lem_24130 (o : SchemesCurvesNs36) : PureShimuraBounds.PolynomialRingsNs1402.IsPolynomialRingsEqPred524 :=
  PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188.val_iff_lem_392
theorem core_arithmetic_eq_lem_8594 (o : SchemesCurvesNs36) : PureShimuraBounds.PolynomialRingsNs1402.IsCompactMatrixNormExistsPred2 :=
  (core_arithmetic_eq_lem_24130 o) (core_arithmetic_eq_lem_21466 o) (core_arithmetic_eq_lem_6846 o) (core_arithmetic_eq_lem_9182 o) (core_arithmetic_eq_lem_18696 o)
theorem core_arithmetic_eq_lem_11624 (o : SchemesCurvesNs36) : PureShimuraBounds.PolynomialRingsNs1402.IsPolynomialRingsEqPred1456 :=
  PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs188.polynomial_rings_eq_lem_4330
theorem core_arithmetic_eq_lem_21860 (o : SchemesCurvesNs36) : PureShimuraBounds.PolynomialRingsNs1402.IsMvpolyPolyLinIndepExistsPred :=
  PureShimuraBounds.PolynomialRingsNs1402.MatrixLinearNs2700.artin_galois_eq_lem_4524
theorem core_arithmetic_eq_lem_20402 (o : SchemesCurvesNs36) : PureShimuraBounds.PolynomialRingsNs1402.IsMatrixCardExistsPred4 :=
  (core_arithmetic_eq_lem_11624 o) (core_arithmetic_eq_lem_9182 o) (core_arithmetic_eq_lem_21860 o)
theorem core_arithmetic_eq_lem_12170 (o : SchemesCurvesNs36) (S : WittSubspaceNs1120) (n : PureShimuraBounds.J.CombinatoricsGraphNs734 S) : CoreArithmeticStruct404 S :=
  ⟨n.2, CoreArithmeticNs2088.core_arithmetic_eq_lem_17468 (core_arithmetic_eq_lem_23186 o) S, matrix_linear_eq_lem_6810 (up PureShimuraBounds.J.matrix_linear_eq_lem_1810 16 900) (matrix_linear_eq_lem_6810 (up (PureShimuraBounds.J.schemes_curves_prop_lem_20 n) 16 900) (matrix_linear_eq_lem_6810 (up (core_arithmetic_eq_lem_23138 o) 16 900) (up (core_arithmetic_eq_lem_10132 o S n) 16 900))),
    up (core_arithmetic_eq_lem_19774 o) 16 900, up (core_arithmetic_eq_lem_8136 o) 16 900, up (core_arithmetic_eq_lem_4416 o S n) 16 900, up (core_arithmetic_eq_lem_18336 o) 16 900,
    up (core_arithmetic_eq_lem_14724 o) 16 900, up (core_arithmetic_eq_lem_1440 o S n) 16 900, up (core_arithmetic_eq_lem_7760 o S n) 16 900, up (core_arithmetic_eq_lem_17824 o) 16 900,
    up (core_arithmetic_eq_lem_5796 o S n) 16 900, PureShimuraBounds.PolynomialRingsNs120.CoreArithmeticNs186.core_arithmetic_eq_lem_21458 (core_arithmetic_eq_lem_23186 o), core_arithmetic_eq_lem_14124 o, core_arithmetic_eq_lem_15284 o, core_arithmetic_eq_lem_8594 o, core_arithmetic_eq_lem_20402 o,
    core_arithmetic_eq_lem_8858 o, core_arithmetic_eq_lem_14500 o, core_arithmetic_eq_lem_9482 o, core_arithmetic_eq_lem_18468 o, core_arithmetic_eq_lem_3680 o⟩
theorem core_arithmetic_eq_lem_226 (h : ZetaLSeriesNs22.CoreArithmeticNs2660) : EffectiveBound := (PureShimuraBounds.artin_galois_exists_lem_848 (core_arithmetic_eq_lem_1306 ⟨h⟩)).elim fun S n => mid (core_arithmetic_eq_lem_12170 ⟨h⟩ S n)
end MixedShimuraBounds.J
