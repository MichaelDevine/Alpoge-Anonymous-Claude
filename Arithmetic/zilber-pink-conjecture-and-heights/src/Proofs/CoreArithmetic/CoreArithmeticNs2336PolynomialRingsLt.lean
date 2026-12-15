import Proofs.CoreArithmetic.CoreArithmeticNs2336CoreArithmeticNs1898
import Proofs.CoreArithmetic.CoreArithmeticNs3752ArtinGalois1700
import Proofs.MatrixLinear.ArtinGaloisNs188DetLe26
import Proofs.CoreArithmetic.CoreArithmeticNs3752CoreArithmeticEqPart2

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs2336
open PureShimura PureShimuraBounds.CoreArithmeticNs3752
variable (o : CoreArithmeticNs1898)
include o
theorem polynomial_rings_lt_lem_158 (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) : X.IsPolynomialRingsNeZeroPred40 (IsCombinatoricsGraphLePred60^[784] F) ∧ X.CoreArithmeticNs938 (IsCombinatoricsGraphLePred60^[784] F) ∧ X.artinGaloisDef_846 (IsCombinatoricsGraphLePred60^[784] F) :=
  ⟨artin_galois_eq_lem_5994 g (@core_arithmetic_eq_lem_388 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o), abelian_heights_le_lem_14 g (@core_arithmetic_eq_lem_23502 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o), computable_eq_lem_18 g (@core_arithmetic_eq_lem_19858 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o)⟩
theorem core_arithmetic_eq_lem_20236 (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) : MatrixLinearNs1876.IsCoreArithmeticExistsPred82 (IsCombinatoricsGraphLePred60^[784] F) := ArtinGaloisNs188.matrix_linear_eq_lem_2614 g (@core_arithmetic_eq_lem_19460 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o)
theorem polynomialRingsDef_34 (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) : MatrixLinearNs1876.IsCoreArithmeticExistsPred404 (IsCombinatoricsGraphLePred60^[784] F) := ArtinGaloisNs188.matrix_linear_eq_lem_11704 g (@core_arithmetic_eq_lem_24796 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o)
theorem core_arithmetic_eq_lem_6640 (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) (e : MatrixLinearNs1292.IsMatrixLinearExistsPred12 F) : PolynomialRingsNs1402.IsPolynomialRingsExistsPred186 (IsCombinatoricsGraphLePred60^[784] F) :=
  ArtinGaloisNs188.matrix_linear_prop_lem_1784 g (@core_arithmetic_eq_lem_13460 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o) (@core_arithmetic_eq_lem_19656 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o) (@core_arithmetic_eq_lem_17044 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) o) e
theorem submoduleAbsDef (deriv_norm_integral_le_lem_2 : PolynomialRingsNs1568.MvpolyPolyIdealStruct6) (derivDef_58 : PolynomialRingsNs1568.PolynomialRingsStruct108) (matrix_linear_eq_lem_2540 : PolynomialRingsNs1568.IsDiffOnDiffDetExistsPred) (IsDerivExistsPred14 : PolynomialRingsNs1568.MvpolyPolyMatrixStruct36) (tb : W.IsMvpolyPolyTotDegExistsPred18) (IsNormLePred22 : PolynomialRingsNs1568.IsPolynomialRingsExistsPred364) (polynomialRingsDef_692 : PolynomialRingsNs1568.IsDiffOnDiffDerivNeZeroPred) (S : WittSubspaceNs1120) (IsSchemesCurvesNeZeroPred10 : CoreArithmeticNs3740.IsMatrixLinearEqZeroPred24 S)
    (mvpoly_poly_tot_deg_exists_lem_18 : W.MvpolyPolyAnalyticStruct4 S) (F : ℕ → ℕ) (g : PolynomialRingsNs712 F) : X.CoreArithmeticNs3754 (IsCombinatoricsGraphLePred60^[784] F) S := fun D n R c a b => by
  letI := matrix_linear_eq_of_mvpoly_poly_lem_4 g
  exact (core_arithmetic_prop_lem_3220 o.val_fld_4368 (core_arithmetic_eq_lem_19254 o) IsSchemesCurvesNeZeroPred10 mvpoly_poly_tot_deg_exists_lem_18 o.val_fld_3844 (core_arithmetic_eq_lem_24380 o) deriv_norm_integral_le_lem_2 derivDef_58 matrix_linear_eq_lem_2540 IsDerivExistsPred14 tb IsNormLePred22 polynomialRingsDef_692 (core_arithmetic_eq_lem_13460 o) (core_arithmetic_eq_lem_19656 o) (core_arithmetic_eq_lem_17044 o)
    (core_arithmetic_eq_lem_6716 o) (core_arithmetic_eq_lem_4536 o) (core_arithmetic_eq_lem_21626 o) D n R c a b).imp fun _ h => ⟨h.1.trans (artin_galois_le_lem_424 g (by decide) R), h.2⟩
end PureShimuraBounds.CoreArithmeticNs2336
