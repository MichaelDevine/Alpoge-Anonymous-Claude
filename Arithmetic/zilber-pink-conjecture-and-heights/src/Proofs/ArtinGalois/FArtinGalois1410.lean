import Proofs.ArtinGalois.PureShimuraBoundsAbs436
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810
import Proofs.PolynomialRings.CoreArithmeticNs1418SchemesCurvesNs450

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimura.PolynomialRingsNs280 Matrix
open MatrixLinearNs2372 (IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
open CoreArithmeticNs1418 (PolynomialRingsNs2300 IsCardExistsPred92)

section
variable (D : PolynomialRingsNs280) (M : ℕ) {κ : Type} (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ)
def artinGaloisDef_1410 (y : IsPolynomialRingsEqPred490 D.n ℝ) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef (D.submoduleDef_14 y) y)
def IsArtinGaloisExistsPred406 (S : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.ConvexMeasureNs1540 U y ∧ D.SchemesCurvesNs30 U N ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)
abbrev artinGaloisDef_1598 := WittSubspaceNs904 D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M)
def IsArtinGaloisExistsPred506 (PP : Finset (matrixLinearDef_768 D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ P ∈ PP, D.PolynomialRingsNs6 P c (arithmeticAction γ y)
def MatrixLinearNs1524 (P : matrixLinearDef_768 D.n) (c C : ℝ) : Prop := ∀ U y N, D.PolynomialRingsNs6 P c y → D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U N →
  ∃ v : CoreArithmeticNs1920 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, submoduleDef_248 (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • submoduleDef_248 a - submoduleDef_248 (v *ᵥ a)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ x = 0
def IsArtinGaloisExistsPred138 (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, MatrixLinearNs2372.F.PolynomialRingsDegreesNs ⊥ d (θ p) → ∃ N ≤ b * d ^ b, IsArtinGaloisExistsPred406 D M (artinGaloisDef_1410 D M p) N
def IsCardAbsExistsPred4 (𝔉 : IsPolynomialRingsEqPred490 D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → PolynomialRingsNs2300 D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (v : IsPolynomialRingsEqPred490 D.n ℝ → CoreArithmeticNs1920 D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w : ℂ → CoreArithmeticNs1920 D.n ℂ),
      D.ArtinGaloisNs2220 y ∧ MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.WittSubspacePointsNs4 (w t) (y t)
def ArtinGaloisNs2300 (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ IsArtinGaloisExistsPred506 D M PP c ∧
  ∀ P ∈ PP, MatrixLinearNs1524 D P c b ∧ IsCardAbsExistsPred4 D θ (D.PolynomialRingsNs6 P c) C
def IsNcardAbsExistsPred28 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ → Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → ∀ V, Closed2 D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), FinitelyGeneratedOfDegree d K ∧ ζ ∈ K ∧ PolynomialRingsNs2300 D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → FinitelyGeneratedOfDegree d K → ζ ∈ K → PolynomialRingsNs2300 D.X θ K δ V →
    {W | Optimal D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | Optimal D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, Optimal D.L D.y₀ Γ V W → (∃ Z, PolynomialRingsNs2300 D.X θ K ω Z ∧ Comp2 D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ IsSubmoduleAbsExistsPred56 D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def CombinatoricsGraphNs618 {r : ℕ} (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ θ' K δ V → PolynomialRingsNs2300 D.X θ K (a * δ) V) ∧ (PolynomialRingsNs2300 D.X θ K δ V → IsMvpolyPolyCoeffExistsPred22 D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def IsAbsIffPred22 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => (∀ S, artinGaloisDef_1598 D M S ↔ ∃ U y, D.ConvexMeasureNs1540 U y ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | artinGaloisDef_1598 D M S ∧ p ∈ S} (artinGaloisDef_1410 D M p) ∧ MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) (artinGaloisDef_1410 D M p) = D.sd p ∧
    ∀ N, IsArtinGaloisExistsPred406 D M (artinGaloisDef_1410 D M p) N ↔ ∃ U, D.ConvexMeasureNs1540 U p ∧ D.finrankDef_12 U p = D.sd p ∧ D.SchemesCurvesNs30 U N
def IsArtinGaloisMemPred16 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ V U N v (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w : ℂ → CoreArithmeticNs1920 D.n ℂ),
  MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) V → D.ArtinGaloisNs2220 y → MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 w) → IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.MatrixLinearNs80 U N v → D.ConvexMeasureNs1540 U (y 0) → D.finrankDef_12 U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.WittSubspacePointsNs4 (w t) (y t)) → MatrixLinearNs2372.F.CoreArithmeticNs78 D.X θ (artinGaloisDef_1410 D M) V (y 0)
def IsArtinGaloisExistsPred570 : Prop := ∀ (D : PolynomialRingsNs280) M, 0 < M → ∃ c PP, 0 < c ∧ IsArtinGaloisExistsPred506 D M PP c
def IsArtinGaloisLtPred6 : Prop := ∀ (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  MatrixLinearNs2372.F.Spec D.X ((S.C D).θ M) (artinGaloisDef_1598 D M) (artinGaloisDef_1410 D M) (IsArtinGaloisExistsPred406 D M) ζ
def IsArtinGaloisExistsPred512 : Prop := ∀ S, IsArtinGaloisEqPred1432 S → ∀ (D : PolynomialRingsNs280) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, IsArtinGaloisExistsPred138 D M ((S.C D).θ M) b
def IsArtinGaloisExistsPred144 : Prop := IsZetaLseriesLtPred2 fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, IsCardAbsExistsPred4 D θ (D.PolynomialRingsNs6 P c) C
def IsArtinGaloisLtPred54 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ b C δ n, ArtinGaloisNs2300 D M θ b C → 0 < n →
  IsCardExistsPred92 D.X θ (artinGaloisDef_1410 D M) (IsArtinGaloisExistsPred406 D M) δ n (b * C δ (2 * n) * b)
def IsMvpolyPolyTotDegExistsPred28 : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → MatrixLinearNs2372.F.Spec D.X θ (artinGaloisDef_1598 D M) (artinGaloisDef_1410 D M) (IsArtinGaloisExistsPred406 D M) ζ →
  ArtinGaloisNs2300 D M θ b C → IsArtinGaloisExistsPred138 D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    IsNcardAbsExistsPred28 D M θ ζ (fun δ e => (absDef_436 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def IsArtinGaloisExistsPred554 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred θ MatrixLinearNs2372.F.AlgebraicNumbers D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ ArtinGaloisNs80 D.L D.y₀ θ' M R ζ' ∧ CombinatoricsGraphNs618 D θ θ' ζ' a

end PureShimuraBounds.F
