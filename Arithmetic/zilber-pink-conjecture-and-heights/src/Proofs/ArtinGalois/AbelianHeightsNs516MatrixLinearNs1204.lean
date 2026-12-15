import Proofs.ArtinGalois.PureShimuraBoundsCombinatoricsGraphNs30
import Proofs.ArtinGalois.TensorLiouvilleNs194ArtinGaloisNs2926
import Proofs.ArtinGalois.QMatrixLinearNs942

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial TensorLiouvilleNs194
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open CoreArithmeticNs1418 (PolynomialRingsNs2300)

section
variable (D : PolynomialRingsNs280) {r : ℕ} (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ)
def MatrixLinearNs1204 (K : Set ℂ) (U : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Prop := ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ U, ∃ y' ∈ U,
  (σ ∘ ·) '' cone_2 D.L D.y₀ θ' {y} = cone_2 D.L D.y₀ θ' {y'}
def IsArtinGaloisLePred44 (M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop := ∀ Λ, D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Λ → Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 → ∀ U (w d e : ℕ) (K : IntermediateField ℚ ℂ),
  0 < e → FinitelyGeneratedOfDegree d K → CutOutInWeight D.L D.y₀ Λ w U → MatrixLinearNs1204 D θ' K U → FewOptimal D.L D.y₀ Λ θ' K (C w e * (d : ℝ) ^ (1 / (e : ℝ))) ((C w 1 * d : ℝ) ^ κ) U
end
def IsTotDegExistsPred4 : Prop := ∀ (B κ : Type) (X : Set B) (θ : B → κ → ℂ) (K : Subfield ℂ) δ V, Countable K → PolynomialRingsNs2300 X θ Set.univ δ V →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, ConvexMeasureNs1122 (σ ∘ θ y) (θ y')) → PolynomialRingsNs2300 X θ K δ V
def IsSumLtPred2 : Prop := IsZetaLseriesLtPred2 fun D M κ _ θ => ∀ r θ' Θ k l a (ξ : ℂ) b C inf_place_fld_8, ComplexAnalyticNs30 D (r := r) θ θ' Θ k l a → 16 ≤ b → Fintype.card κ ≤ b → r ≤ b →
  k ≤ b → PolynomialRingsNs410 b ξ → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ξ}) →
  (∀ σ : ℂ ≃+* ℂ, σ ξ = ξ → ∀ y ∈ D.X, ∃ y' ∈ D.X, ConvexMeasureNs1122 (σ ∘ θ y) (θ y')) → FinrankLinIndepLogStruct D M θ ξ C inf_place_fld_8 →
    IsArtinGaloisLePred44 D θ' M (fun w e => absDef_436 3 b * (C w (b * e) + C w 1 + 1) ^ b) inf_place_fld_8
def IsMatrixLinearExistsPred50 : Prop := ∀ (D : PolynomialRingsNs280) M s r θ' ζ b₀ b C C' κ, 0 < M → 3 ∣ M → ArtinGaloisNs80 D.L D.y₀ (r := r) θ' M s ζ → IsAbsExistsPred132 D 1 b₀ →
  (s * M ^ D.n ^ 2).factorial + 2 ^ s * s + (D.n * b₀ + D.n + 1) ^ (s + 1) ≤ b → 0 < κ → IsArtinGaloisLePred44 D θ' M C κ →
  (∀ δ e, b ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e) → AbelianHeightsStruct78 D.L D.y₀ θ' M s ζ C' κ
def IsCardLePred10 : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] r θ θ' Θ k l a b S, ComplexAnalyticNs30 D (κ := κ) (r := r) θ θ' Θ k l a → ContainsSpecialLinear b → Fintype.card κ ≤ b →
  r ≤ b → l ≤ b → (∀ m, PolynomialRingsNs8 b (a m)) → IsArtinGaloisEqPred1512 b (· ∈ ArtinGaloisNs2926 D.X θ) → Q.MatrixLinearNs942 b D.X θ S → IsMvpolyPolyAbsExistsPred52 D.L D.y₀ θ' (A 60 b) S
def IsMatrixLinearEqPred1446 : Prop := ∀ (D : PolynomialRingsNs280) M Γ, 0 < M → SchemesCurvesGaloisNs D.L D.y₀ Γ → ∀ S V W, Optimal D.L D.y₀ Γ V W →
  IsLeast {S | WittSubspaceNs904 D.L D.y₀ Γ S ∧ W ⊆ S} S → Comp2 D.L D.y₀ Γ W (V ∩ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) S)
def IsArtinGaloisExistsPred218 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ J ∈ matrix_linear_nonempty_lem_12 L, ∀ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∀ M R r (θ : Fin r → MatrixLinearNs718 L J → ℂ) ζ, ArtinGaloisNs80 L J θ M R ζ →
  ∃ θ' : Fin r → MatrixLinearNs718 L J' → ℂ, ArtinGaloisNs80 L J' θ' M R ζ ∧ ∀ C k c, AbelianHeightsStruct78 L J' θ' M R ζ C k ∧ IsArtinGaloisEqPred172 L J' θ' M c →
    AbelianHeightsStruct78 L J θ M R ζ C k ∧ IsArtinGaloisEqPred172 L J θ M c
def IsMatrixLinearEqPred862 : Prop := F.IsArtinGaloisLtPred6 → IsCardLePred56 → IsMatrixLinearExistsPred482 → IsCardExistsPred134 → IsArtinGaloisExistsPred218 → IsSumLtPred2 → IsMatrixLinearExistsPred50 → IsCardLePred10 → IsMatrixLinearEqPred1446 → ∀ F, ArtinGaloisStruct214 F → IsArtinGaloisExistsPred504 F → Q.IsMvpolyPolyCardExistsPred32 F → WittSubspaceNs138

end PureShimuraBounds.AbelianHeightsNs516
