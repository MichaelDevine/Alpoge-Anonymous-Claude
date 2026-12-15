import Proofs.ArtinGalois.PureShimuraBoundsCoreArithmeticNs2580
import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.G
open PureShimura

def IsCoreArithmeticLePred84 : Prop := ∀ (D : PolynomialRingsNs280) R, ContainsSpecialLinear R → ConvexMeasurePermNs D.L R → ∀ U y X, D.ConvexMeasureNs1540 U y → D.finrankDef_12 U y ≤ D.sd y → MatrixLinearNs806.MatrixLinearNs1724 U X →
  MatrixLinearNs806.MatrixLinearNs1724 (D.submoduleDef_14 y) ((X + 2) ^ A 9 R)
def IsMatrixExistsPred116 : Prop := MatrixLinearNs806.IsMatrixLinearEqPred658 fun D D' E e => ∀ R, ContainsSpecialLinear R → E.n ≤ R → ∀ (G : MatrixLinearNs1520 E.n) (X : ℕ), MatrixLinearNs806.MatrixLinearNs1724 G X → (∀ b, MatrixLinearNs806.card_abs_prod_le_lem e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : IsPolynomialRingsEqPred490 D.n ℤ) (b : IsPolynomialRingsEqPred490 D'.n ℚ), MatrixLinearNs806.card_abs_prod_le_lem e (submoduleDef_248 a) b ∈ G → ∃ t, (N : ℚ) • b = submoduleDef_248 t
def IsArtinGaloisExistsPred218 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∀ M R r (θ' : Fin r → MatrixLinearNs718 L J' → ℂ) ζ k,
  ArtinGaloisNs80 L J' θ' M R ζ → IsMvpolyPolyPrimeSpectrumExistsPred2 L J' θ' M ζ k → ∃ θ : Fin r → MatrixLinearNs718 L J → ℂ, ArtinGaloisNs80 L J θ M R ζ ∧ IsMvpolyPolyPrimeSpectrumExistsPred2 L J θ M ζ k
def IsMatrixLinearEqPred862 : Prop := PureShimuraBounds.F.IsArtinGaloisLtPred6 → PureShimuraBounds.F.IsMvpolyPolyTotDegExistsPred28 → IsCoreArithmeticLePred84 → IsMatrixExistsPred116 → IsArtinGaloisExistsPred218 → ∀ F, ArtinGaloisStruct214 F → IsArtinGaloisExistsPred554 F → PolynomialRingsNs24

end PureShimuraBounds.G
