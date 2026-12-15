import Proofs.ArtinGalois.CoreArithmeticNs3752PolyCoeffNat
import Proofs.MatrixLinear.CoreArithmeticNs3740MatrixLinearLe
import Proofs.ArtinGalois.XMatrixLinearPred94

set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3752
variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F)
theorem artin_galois_prop_lem_1700 {h i n R : ℕ} {P : ℕ → Prop} (x : @WittSubspaceNs304 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) _ ((CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 .top) (convex_measure_le_lem_54 h) CoreArithmeticNs3798 P) (l : n ≤ R) (e : 7 * h ≤ i) :
    ∃ c ≤ IsCombinatoricsGraphLePred60^[i] F R, P c := (@WittSubspaceNs304.core_arithmetic_eq_zero_lem_8 (matrix_linear_eq_of_mvpoly_poly_lem_4 g) _ _ R _ _ _ x ⟨l, trivial⟩).imp fun _ a => ⟨le_trans a.1 (artin_galois_le_lem_424 g e R), a.2⟩
theorem artin_galois_eq_lem_5994 (h : @PureShimura.CoreArithmeticNs3740.MatrixLinearNs936 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) : X.IsPolynomialRingsNeZeroPred40 (IsCombinatoricsGraphLePred60^[784] F) := fun n _ _ l => artin_galois_prop_lem_1700 g (h n) l (by decide)
theorem abelian_heights_le_lem_14 (h : @PureShimura.CoreArithmeticNs3740.MatrixLinearNs1174 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) : X.CoreArithmeticNs938 (IsCombinatoricsGraphLePred60^[784] F) := fun n _ _ l => artin_galois_prop_lem_1700 g (h n) l (by decide)
theorem computable_eq_lem_18 (h : @PureShimura.CoreArithmeticNs3740.MatrixLinearNs2906 (matrix_linear_eq_of_mvpoly_poly_lem_4 g)) : X.artinGaloisDef_846 (IsCombinatoricsGraphLePred60^[784] F) := fun n _ _ l => artin_galois_prop_lem_1700 g (h n) l (by decide)
end PureShimuraBounds.CoreArithmeticNs3752
