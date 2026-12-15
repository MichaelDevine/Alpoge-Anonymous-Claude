import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticNs14
import Proofs.PolynomialRings.AbelianHeightsNs190ComplexAnalyticMvpoly
import Proofs.CoreArithmetic.PolynomialRingsNs1040ConvexMeasure34
import Proofs.CombinatoricsGraph.PolynomialRingsNs1818CombinatoricsGraphLe
import Proofs.PolynomialRings.MatrixLinearNs434PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1070PolynomialRingsLe
import Proofs.CoreArithmetic.NAbsLe420

set_option autoImplicit false
namespace PureShimuraBounds.Z.CoreArithmeticNs186
open PureShimura PureShimura.Z
theorem matrix_linear_le_lem_4 (o : CoreArithmeticNs14) : IsLogHeightDiscrFinrankExistsPred30 := have i := (PureShimuraBounds.K.PolynomialRingsNs1070.polyIdealPrimeDef K.CoreArithmeticNs186.core_arithmetic_eq_lem_19180 K.CoreArithmeticNs186.polynomialRingsDef_528 K.CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36 K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224 K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386)
  finrank_val_exists_of_mvpoly_poly_lem o i (fun y => MatrixLinearNs434.polynomial_rings_eq_lem_3196 y i K.CoreArithmeticNs186.core_arithmetic_eq_lem_19180 K.CoreArithmeticNs186.core_arithmetic_eq_lem_8224) (AbelianHeightsNs190.polynomial_rings_eq_lem_5122 o.h0 o.f1 o.p1 o.core_arithmetic_ne_zero_lem_70) PolynomialRingsNs1040.matrix_linear_ne_zero_lem_198 (PolynomialRingsNs1040.matrix_linear_prop_of_prime_lem_14 (ConvexMeasureSitesNs.deriv_eq_of_has_deriv_lem o.cn o.matrix_linear_le_lem_368 PureShimura.Z.A.den PureShimura.Z.A.euclid_norm_eq_lem_8))
theorem fin {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (r : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (s : PolynomialRingsNs736.IsDetIffPred8 F) : IsMvpolyPolyMatrixEventuallyPred (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) := PolynomialRingsNs1818.matrix_linear_eq_lem_8706 _ (N.core_arithmetic_eq_lem_8354 g) (PolynomialRingsNs1818.combinatorics_graph_eq_lem_3284 F g r s)
theorem matrix_linear_eq_lem_3238 (o : CoreArithmeticNs14) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (n : ExplicitInequalities F S) (r : PureShimuraBounds.IsArtinGaloisExistsPred504 F) (c : PolynomialRingsNs736.IsDiffAbsExistsPred F) (t : PolynomialRingsNs736.IsDiffExistsPred10 F) (m : PolynomialRingsNs736.complexAnalyticDef_122 F)
    (p : PolynomialRingsNs736.complexAnalyticDef_18 F S) (d : PolynomialRingsNs736.IsIdealTotDegLtPred F S) (q : PolynomialRingsNs736.complexAnalyticDef_108 F S) (f : IsMvpolyPolyMatrixEventuallyPred F) : IsAbelianHeightsEqPred618 (IsCombinatoricsGraphLePred60 (artinGaloisDef (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)))) S :=
  MatrixLinearNs1588.matrix_linear_eq_lem_3238 (matrix_linear_le_lem_4 o) _ S (N.core_arithmetic_eq_lem_8354 g) (MatrixLinearNs1588.core_arithmetic_prop_lem_1676 F S g n r c t m p d q f)
end PureShimuraBounds.Z.CoreArithmeticNs186
