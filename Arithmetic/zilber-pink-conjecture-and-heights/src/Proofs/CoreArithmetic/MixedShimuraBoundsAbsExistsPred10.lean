import Proofs.PolynomialRings.MixedShimuraBoundsCoreArithmeticInj
import Proofs.MatrixLinear.BMatrixLinearExpansion

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 ArtinGaloisStruct594 IsCoreArithmeticLePred402)
open CoreArithmeticNs1418 (PolynomialRingsNs2300)
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)

section
variable {n : ℕ} (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (Γ : Subgroup (matrixLinearDef_768 n)) {P κ : Type} (X : Set P) (Θ : P → κ → ℂ) (PolynomialRingsNs272 : Set P → Prop) (σ : IsPolynomialRingsEqPred490 n ℂ → P)
def IsAbsExistsPred10 (W : Set (IsPolynomialRingsEqPred490 n ℂ)) : Set P := {p ∈ X | ∃ μ ∈ W, ConvexMeasureNs1122 (Θ (σ μ)) (Θ p)}
structure MatrixLinearNs898 : Prop where
  mem : Set.MapsTo σ (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) X
  sep : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ConvexMeasureNs1122 (Θ (σ μ)) (Θ (σ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ
  polynomial_rings_eq_lem_4332 : (∀ S, MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ S → PolynomialRingsNs272 (IsAbsExistsPred10 X Θ σ S)) ∧
    ∀ Z ⊆ IsAbsExistsPred10 X Θ σ (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀), PolynomialRingsNs272 Z → ∃ S, MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ S ∧ Z = IsAbsExistsPred10 X Θ σ S
def CoreArithmeticNs3878 (c : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ δ V → PolynomialRingsNs2300 X Θ Set.univ (c δ) (IsAbsExistsPred10 X Θ σ V)
def CoreArithmeticNs3786 (c : ℕ → ℕ) : Prop := ∀ δ Z, PolynomialRingsNs2300 X Θ Set.univ δ Z → CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ (c δ) {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | σ μ ∈ Z}
def IsCoreArithmeticEqZeroPred20 : Prop := ∀ x ∈ matrixLinearDef_1292 D.L D.w ℚ 0, (∀ v ∈ matrixLinearDef_1292 D.L D.w ℚ 1 ∪ matrixLinearDef_1292 D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0
end
def IsMonoCardLePred : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Γ (P κ : Type) [Fintype κ] X (Θ : P → κ → ℂ) 𝒯 PolynomialRingsNs272 σ b (c c' : ℕ → ℕ), MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ →
  MatrixLinearNs2372.F.ArtinGaloisNs80 X Θ 𝒯 → MatrixLinearNs2372.F.IsAbsExistsPred300 X (polynomial_rings_iff_lem_218 Θ) PolynomialRingsNs272 → MatrixLinearNs898 D μ₀ Γ X Θ PolynomialRingsNs272 σ → ContainsSpecialLinear b → Fintype.card κ ≤ b → Monotone c → (∀ x, x ≤ c x) →
  CoreArithmeticNs3878 D μ₀ Γ X Θ σ c → CoreArithmeticNs3786 D μ₀ Γ X Θ σ c → IsPolynomialRingsEqPred334 X Θ PolynomialRingsNs272 c' → OptimalBound D.IsWittSubspaceLePred2 μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def IsComplexAnalyticMemPred4 : Prop := IsConvexMeasureNeZeroPred fun _ D μ₀ _ r B _ e M _ _ Θ Γ => MatrixLinearNs2372.F.IsAbsExistsPred300 (B.X r) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M ⊥) ∧ MatrixLinearNs898 D μ₀ Γ (B.X r) Θ (PolynomialRingsNs272 M ⊥) e.σ ∧
  ∀ c, ConstantFamily e Θ M Γ c → CoreArithmeticNs3878 D μ₀ Γ (B.X r) Θ e.σ c ∧ CoreArithmeticNs3786 D μ₀ Γ (B.X r) Θ e.σ c
def IsCoreArithmeticEqPred2688 : Prop := IsConvexMeasureEqPred2 → IsComplexAnalyticExistsPred32 → IsMatrixLinearExistsPred648 → IsPolynomialRingsDvdPred4 → IsMonoCardLePred → IsComplexAnalyticMemPred4 → IsMatrixLinearEventuallyPred20 → IsMatrixLinearLtPred70 → IsMonoExistsPred2 → ∀ S, IsMonoExistsPred6 S → IsArtinGaloisExistsPred176
def IsCoreArithmeticEqPred692 (F : ℕ → ℕ) (S : WittSubspaceNs1120) : Prop := ∀ g r M R (B : CoreArithmeticNs3622 g), ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → ArtinGaloisNs298.CombinatoricsGraphNs938 g r M R → MatrixLinearNs2200 B R →
  IsPolynomialRingsEqPred334 (B.X r) (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)) (PolynomialRingsNs272 M ⊥) fun δ => F (δ + R)
def IsArtinGaloisEqPred972 : Prop := IsPolynomialRingsEqPred1482 → IsMonoCardLePred → IsComplexAnalyticMemPred4 → IsMatrixLinearEventuallyPred20 → IsMatrixLinearLtPred70 → ∀ F S, ArtinGaloisStruct594 F → (∀ R, ContainsSpecialLinear R → F R ≤ ack 23 R) → PureShimuraBounds.ExplicitInequalities F S →
  IsCardSumExistsPred10 F → IsPolynomialRingsExistsPred502 F → IsPolynomialRingsLePred144 F S → IsCoreArithmeticEqPred692 F S → EffectiveBound

section
variable {n g r g' : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) (τ : IsPolynomialRingsEqPred490 B.D.n ℝ → ArtinGaloisNs1088 g')
def sumDef_8 (μ : IsPolynomialRingsEqPred490 n ℂ) : ArtinGaloisNs1088 ((g + g') + (r + 0)) := OptimalSubvarieties.zmodDef_96 (e.σ μ).1 (show ArtinGaloisNs1088 (g' + 0) from τ (e.σ μ).2)
def MatrixLinearNs380 (M : ℕ) (Γ : Subgroup (matrixLinearDef_768 n)) : Prop := MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ ∧ ∀ γ ∈ Γ, ∃ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∃ δ, ∃ δ' ∈ MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g' M, PureShimuraBounds.B.IsFinrankEqPred22 τ δ δ' ∧
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 = MatrixLinearNs2372.combinatoricsGraphDef_32 β.1 * e.ρ x
end
variable (F : ℕ → ℕ)
def IsPolynomialRingsEqPred1150 (Q : ∀ (n : ℕ) (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (g r : ℕ) (B : CoreArithmeticNs3622 g) (𝔲 : OptimalSubvarieties.Sub r) (_ : CoreArithmeticNs40 D μ₀ r B 𝔲) (g' : ℕ),
    (IsPolynomialRingsEqPred490 B.D.n ℝ → ArtinGaloisNs1088 g') → ℕ → ℕ → Prop) : Prop :=
  IsPolynomialRingsEqPred1054 fun n D μ₀ g r B 𝔲 e => ∀ g' m (c : MatrixLinearNs642.CombinatoricsGraphNs30 B.D.L B.D.y₀ g' m) τ q M R, IsMatrixExistsPred86 e R → IsCoreArithmeticLePred402 c R → PureShimuraBounds.B.SchemesCurvesNs922 c τ → 0 < q → q ≤ R →
    PureShimuraBounds.B.CoreArithmeticNs3426 c q → ArtinGaloisNs298.ConvexMeasureSitesNs 9 (g + g') M → Q n D μ₀ g r B 𝔲 e g' τ M R
def IsPolynomialRingsExistsPred364 : Prop := IsPolynomialRingsEqPred1054 fun _ D _ g _ B _ e => IsCoreArithmeticEqZeroPred20 D → ∀ R, IsMatrixExistsPred86 e R → ∃ (m : ℕ) (c : MatrixLinearNs642.CombinatoricsGraphNs30 B.D.L B.D.y₀ g m), IsCoreArithmeticLePred402 c (F R)
def IsComplexAnalyticLePred8 : Prop := IsPolynomialRingsEqPred1150 fun _ D μ₀ g r _ _ e g' τ M R => (F R).factorial ∣ M → ∃ Γ, MatrixLinearNs380 e τ M Γ ∧ WittSubspaceNs16 D μ₀ Γ (F (R + M)) ∧
  MatrixLinearNs898 D μ₀ Γ (OptimalSubvarieties.absDef_574 (g + g') (r + 0)) (OptimalSubvarieties.co M) (OptimalSubvarieties.MatrixLinearNs192.TensorLiouvilleNs24 M) (sumDef_8 e τ)
def IsCoreArithmeticEqPred2584 : Prop := IsPolynomialRingsEqPred1150 fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, MatrixLinearNs380 e τ M Γ →
  CoreArithmeticNs3786 D μ₀ Γ (OptimalSubvarieties.absDef_574 (g + g') (r + 0)) (OptimalSubvarieties.co M) (sumDef_8 e τ) fun δ => F (δ + R + M)
def IsCoreArithmeticEqPred1296 : Prop := IsPolynomialRingsEqPred1150 fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, MatrixLinearNs380 e τ M Γ → MatrixLinearNs898 D μ₀ Γ (OptimalSubvarieties.absDef_574 (g + g') (r + 0)) (OptimalSubvarieties.co M) (OptimalSubvarieties.MatrixLinearNs192.TensorLiouvilleNs24 M) (sumDef_8 e τ) →
  CoreArithmeticNs3878 D μ₀ Γ (OptimalSubvarieties.absDef_574 (g + g') (r + 0)) (OptimalSubvarieties.co M) (sumDef_8 e τ) fun δ => F (δ + R + M)
def IsCoreArithmeticLePred454 : Prop := IsMonoCardLePred → IsMatrixLinearEventuallyPred20 → IsMatrixLinearLtPred70 → PureShimuraBounds.B.IsMatrixLinearExistsPred190 → OptimalSubvarieties.MatrixLinearNs192.IsPolynomialRingsEqPred342 → ∀ F, PolynomialRingsNs712 F → (∀ R, ContainsSpecialLinear R → F R ≤ ack 11 R) →
  IsCardSumExistsPred10 F → IsPolynomialRingsExistsPred364 F → IsComplexAnalyticLePred8 F → IsCoreArithmeticEqPred2584 F → IsCoreArithmeticEqPred1296 F → IsMatrixLinearEqZeroPred18
end MixedShimuraBounds
