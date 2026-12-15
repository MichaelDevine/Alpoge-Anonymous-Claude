import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet
import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6
open Matrix Complex PureShimura
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 IsMultiplicativeSpectrumPoint combinatoricsGraphDef_32 matrixDef_792 matrixDef_106)
open OptimalSubvarieties (absDef_574 matrixLinearDef_1370 tau_2 low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IsMatrixExistsPred248 : Prop := OptimalSubvarieties.PolynomialRingsNs1928 fun g r M 𝔲 𝒟 => ∃ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (Γ : Subgroup (matrixLinearDef_768 n)) (ε : ArtinGaloisNs1088 (g + r) → IsPolynomialRingsEqPred490 n ℂ),
  μ₀ ∈ matrix_linear_nonempty_lem_12 D ∧ SchemesCurvesGaloisNs D μ₀ Γ ∧ Set.BijOn ε (absDef_574 g r) (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) ∧ matrixLinearDef_510 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  (∀ T ∈ absDef_574 g r, ∀ T' ∈ absDef_574 g r, Eqv D Γ (ε T) (ε T') ↔ T' ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T)) ∧
  (∀ W ⊆ absDef_574 g r, OptimalSubvarieties.Closed2 (absDef_574 g r) 𝒟.polynomial_rings_iff_lem_218 W ↔ OptimalSubvarieties.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) (ε '' W)) ∧
  (∀ S, 𝒟.PolynomialRingsNs272 S → S ⊆ absDef_574 g r ∧ WittSubspaceNs904 D μ₀ Γ (ε '' S)) ∧ ∀ S', WittSubspaceNs904 D μ₀ Γ S' → ∃ S, 𝒟.PolynomialRingsNs272 S ∧ ε '' S = S'

section
variable {n g r : ℕ} (𝔲 : OptimalSubvarieties.Sub r) (D : SchemesCurvesNs262 n) (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ)
structure PolynomialRingsNs1260 : Prop where
  inj : Function.Injective ρ
  IsMatrixLinearLePred72 : ∀ A, OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A ↔ ∃ x, ρ x = A
  int : ∀ x, (∃ b, x = submoduleDef_248 b) ↔ ∃ B, ρ x = combinatoricsGraphDef_32 B
  matrix_linear_le_of_matrix_lem_2 : ∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w : ρ D.w = -OptimalSubvarieties.IsConvexMeasureLtPred g r
  u : (∀ S ∈ 𝔲, S.IsSymm) ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ OptimalSubvarieties.subsetEqualIndicator g 𝔲
def artinGaloisDef_56 (K : Type) [Field K] : IsPolynomialRingsEqPred490 n K →ₗ[K] AbelianHeightsNs14 (g + r) K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
def ArtinGaloisNs1958 (T : ArtinGaloisNs1088 (g + r)) (μ : IsPolynomialRingsEqPred490 n ℂ) : Prop := T ∈ absDef_574 g r ∧ OptimalSubvarieties.matrixLinearDef_1292 T = (2 * I) • artinGaloisDef_56 ρ ℂ μ
def MatrixLinearNs2008 (K : Type) [Field K] (p : AbelianHeightsNs14 (g + r) K) (a : CoreArithmeticNs1920 n K) : Prop := p ∈ symplecticGroup (Fin (g + r)) K ∧
  (∀ j, p *ᵥ low K g j = low K g j) ∧ ∀ x, artinGaloisDef_56 ρ K (a *ᵥ x) * p = p * artinGaloisDef_56 ρ K x
def TensorLiouvilleNs146 (Λ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))) (Γ : Subgroup (matrixLinearDef_768 n)) : Prop :=
  (∀ γ ∈ Γ, ∃ β ∈ Λ, MatrixLinearNs2008 ρ ℚ (combinatoricsGraphDef_32 β.1) (γ.1.map Int.cast)) ∧ ∀ β ∈ Λ, ∃ γ ∈ Γ, MatrixLinearNs2008 ρ ℚ (combinatoricsGraphDef_32 β.1) (γ.1.map Int.cast)
end
def IsMatrixLinearEqPred658 (Q : ∀ {n g r : ℕ}, OptimalSubvarieties.Sub r → SchemesCurvesNs262 n → (IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ) → ArtinGaloisNs1088 (g + r) → IsPolynomialRingsEqPred490 n ℂ → Prop) : Prop :=
  ∀ n g r 𝔲 D ρ T₀ μ₀, PolynomialRingsNs1260 𝔲 D ρ → ArtinGaloisNs1958 ρ T₀ μ₀ → @Q n g r 𝔲 D ρ T₀ μ₀

def IsPolynomialRingsExistsPred314 : Prop := ∀ g r (𝔲 : OptimalSubvarieties.Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ (n : ℕ) (D : SchemesCurvesNs262 n) (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ), PolynomialRingsNs1260 𝔲 D ρ
def IsMatrixPrimeNormExistsPred4 : Prop := ∀ n g r (𝔲 : OptimalSubvarieties.Sub r) (D : SchemesCurvesNs262 n) (ρ : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ), PolynomialRingsNs1260 𝔲 D ρ →
  ∀ (K : Type) [Field K] [CharZero K], Function.Injective (artinGaloisDef_56 ρ K) ∧
    (∀ A, (∃ x, artinGaloisDef_56 ρ K x = A) ↔ ∃ c a v S, MatrixLinearNs2372.PolynomialRingsNs660 a ∧ S.IsSymm ∧ A = OptimalSubvarieties.linearRecurrenceDef c a v S) ∧
    (∀ x y, artinGaloisDef_56 ρ K (ad D.L K x *ᵥ y) = artinGaloisDef_56 ρ K x * artinGaloisDef_56 ρ K y - artinGaloisDef_56 ρ K y * artinGaloisDef_56 ρ K x) ∧
    (∀ x, x ∈ matrixLinearDef_1292 D.L D.w K 0 ↔ ∃ c a, artinGaloisDef_56 ρ K x = OptimalSubvarieties.linearRecurrenceDef c a 0 0) ∧ (∀ x, x ∈ matrixLinearDef_1292 D.L D.w K 1 ↔ ∃ v, artinGaloisDef_56 ρ K x = OptimalSubvarieties.linearRecurrenceDef 0 0 v 0) ∧
    ∀ x, x ∈ matrixLinearDef_1292 D.L D.w K 2 ↔ ∃ S, artinGaloisDef_56 ρ K x = OptimalSubvarieties.linearRecurrenceDef 0 0 0 S
def IsPolynomialRingsExistsPred100 : Prop := IsMatrixLinearEqPred658 fun _ D ρ _ μ₀ => μ₀ ∈ matrix_linear_nonempty_lem_12 D ∧ ∀ μ, μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ ↔ ∃ T, ArtinGaloisNs1958 ρ T μ
def IsConvexMeasureEventuallyPred32 : Prop := IsMatrixLinearEqPred658 fun _ D ρ T₀ μ₀ => (∀ p a, MatrixLinearNs2008 ρ ℝ p a → IsMatrixLinearEqPred634 D μ₀ a) ∧
  (∀ T μ, ArtinGaloisNs1958 ρ T μ → (matrixLinearDef_1370 T).map im = (matrixLinearDef_1370 T₀).map im → ∃ p a, MatrixLinearNs2008 ρ ℝ p a ∧ a.map ofReal *ᵥ μ = μ₀) ∧
  ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ T μ T', ArtinGaloisNs1958 ρ T μ → ArtinGaloisNs1958 ρ T' (a.map ofReal *ᵥ μ) → (matrixLinearDef_1370 T').map im = (matrixLinearDef_1370 T).map im
def IsPolynomialRingsExistsPred442 : Prop := IsMatrixLinearEqPred658 fun {_ g r} _ D ρ _ μ₀ => ∀ Λ : Subgroup (IsMultiplicativeSpectrumPoint (g + r)), (∀ β ∈ Λ, OptimalSubvarieties.MatrixLinearNs1276 β) →
  (∃ G : Finset (IsMultiplicativeSpectrumPoint (g + r)), ∀ β, OptimalSubvarieties.MatrixLinearNs1276 β → ∃ β' ∈ G, OptimalSubvarieties.MatrixLinearNs1276 β' ∧ β'⁻¹ * β ∈ Λ) → ∃ Γ, SchemesCurvesGaloisNs D μ₀ Γ ∧ TensorLiouvilleNs146 ρ Λ Γ
def IsMatrixDetEqPred : Prop := ∀ (G N : ℕ) (l : ArtinGaloisNs1088 G →ₗ[ℂ] IsPolynomialRingsEqPred490 N ℂ) (l' : IsPolynomialRingsEqPred490 N ℂ →ₗ[ℂ] ArtinGaloisNs1088 G), (∀ w, l (l' w) = w ∧ (l' w).IsSymm) →
  (∀ S : ArtinGaloisNs1088 G, S.IsSymm → l' (l S) = S) → N = G * (G + 1) / 2 ∧ ∀ d : ArtinGaloisNs1088 G,
    (Matrix.of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1))
def IsAbsNeZeroPred40 : Prop := ∀ g M, ∃ (C : ℝ) (N : ℕ), ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, ‖MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ‖ ≤ C * (1 + ∑ i, ∑ j, |MatrixLinearNs2372.artinGaloisDef_132 τ i j|) ^ N
def MvpolyPolyCoeffStruct60 : Prop := IsMatrixLinearEqPred658 fun {n g r} _ D ρ _ μ₀ => matrixLinearDef_510 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  ∃ (B : ArtinGaloisNs1088 (g + r) → MatrixLinearNs718 D μ₀) (t : MatrixLinearNs718 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ),
    Differentiable ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => B (Matrix.of T)) ∧ (∀ F, (Matrix.of (t F)).IsSymm) ∧
    ∀ T μ, ArtinGaloisNs1958 ρ T μ → IsFrame D μ₀ μ (B T) ∧ (∀ F, IsFrame D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F) ∧
      ∀ p (a : CoreArithmeticNs1920 n ℂ) T', MatrixLinearNs2008 ρ ℂ p a → ArtinGaloisNs1958 ρ T' (a *ᵥ μ) → ∃ (d : ArtinGaloisNs1088 (g + r)) (y : CoreArithmeticNs1920 (matrixLinearDef_510 D μ₀) ℂ), p * matrixDef_106 T = matrixDef_106 T' * d ∧
        d.det ≠ 0 ∧ (d = 1 → y = 1) ∧ y.det ^ 2 = d.det ^ (2 * (g + r + 1)) ∧ aᵀ * Matrix.of (B T') * y = Matrix.of (B T)
def IsPolynomialRingsEqPred1216 (Q : ∀ {n g r : ℕ} (_M : ℕ) (𝔲 : OptimalSubvarieties.Sub r), SchemesCurvesNs262 n → (IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] AbelianHeightsNs14 (g + r) ℚ) → IsPolynomialRingsEqPred490 n ℂ → Subgroup (matrixLinearDef_768 n) → Prop) : Prop :=
  IsMatrixLinearEqPred658 fun {n g r} 𝔲 D ρ _ μ₀ => ∀ M c 𝒯 Γ, OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯 → TensorLiouvilleNs146 ρ (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) Γ → @Q n g r M 𝔲 D ρ μ₀ Γ
def SchemesCurvesNs34 : Prop := IsPolynomialRingsEqPred1216 fun {_ g r} M _ D ρ μ₀ Γ => ∀ F ∈ forms D μ₀ Γ,
  OptimalSubvarieties.Closed2 (absDef_574 g r) (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 (OptimalSubvarieties.co M)) {T | ∃ μ, ArtinGaloisNs1958 ρ T μ ∧ F μ = 0}
def ArtinGaloisNs674 : Prop := IsPolynomialRingsEqPred1216 fun {_ g r} M 𝔲 D ρ μ₀ _ => ∀ 𝒟 : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲, ∀ f ∈ 𝒟.polynomial_rings_iff_lem_218, ∃ F ∈ IsNormAbsExistsPred8 D μ₀, ∀ T μ, ArtinGaloisNs1958 ρ T μ → F μ = f T
def IsMvpolyPolyCardExistsPred32 : Prop := IsPolynomialRingsEqPred1216 fun {_ g r} M 𝔲 D ρ μ₀ Γ =>
  (∀ T μ μ', ArtinGaloisNs1958 ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T), ArtinGaloisNs1958 ρ T' μ')) ∧
  ∀ S', WittSubspaceNs904 D μ₀ Γ S' ↔ ∃ 𝔥 T, OptimalSubvarieties.ConvexMeasureNs1540 𝔥 T ∧ OptimalSubvarieties.subsetEqualIndicator g 𝔲 ≤ 𝔥 ∧
    S' = {μ | ∃ T' ∈ MatrixLinearNs2372.abelian_heights_le_lem_94 (OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) (OptimalSubvarieties.submoduleAbsDef 𝔥 T), ArtinGaloisNs1958 ρ T' μ}

end MixedShimura.MatrixLinearNs6
