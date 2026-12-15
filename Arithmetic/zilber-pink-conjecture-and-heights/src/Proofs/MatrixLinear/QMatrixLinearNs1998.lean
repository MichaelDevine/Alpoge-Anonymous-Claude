import Proofs.MatrixLinear.QMatrixLinearNs466
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsExistsPred10

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MvPolynomial
open PureShimuraBounds (ContainsSpecialLinear A PolynomialRingsNs712 ArtinGaloisStruct594 IsArtinGaloisEqPred1512)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
def MatrixLinearNs1998 {P κ : Type} [Fintype κ] (Θ : P → κ → ℂ) (R : ℕ) (W : Set P) : Prop := IsArtinGaloisEqPred1512 R fun z => ∃ p ∈ W, ConvexMeasureNs1122 (Θ p) z
def IsDiffExistsPred4 : Prop := ∀ (κ : Type) [Fintype κ] R, ContainsSpecialLinear R → Fintype.card κ ≤ R →
  (∀ η (𝓔 : Set (MvPolynomial (Option κ) ℤ)), WittSubspaceNs1056 R η → (∀ P ∈ 𝓔, MatrixLinearNs466 R P) →
    IsArtinGaloisEqPred1512 (A 9 R) fun x : κ → ℂ => ∀ P ∈ 𝓔, ∀ s : ℂ, s ≠ 0 → aeval (fun o => o.elim η (s • x)) P = 0) ∧
  ∀ C : (κ → ℂ) → Prop, IsArtinGaloisEqPred1512 R C → ∃ η, WittSubspaceNs1056 (A 20 R) η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, MatrixLinearNs466 (A 20 R) P) ∧
    ∀ x, (∀ P ∈ 𝓔, aeval (fun o => o.elim η x) P = 0) ↔ ∀ f : MvPolynomial κ ℂ, (∀ y, C y → eval y f = 0) → eval x f = 0
def IsMvpolyPolyIdealLePred22 : Prop := ComplexAnalyticNs36 fun _ D μ₀ => ∀ Λ Γ V, Λ ≤ Γ → MixedShimura.SchemesCurvesGaloisNs D μ₀ Λ → MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ →
  OptimalSubvarieties.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D μ₀ Γ) V → OptimalSubvarieties.Closed2 (matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (forms D.IsWittSubspaceLePred2 μ₀ Λ) V ∧
    ∀ W, OptimalWithin D μ₀ Γ V W → ∃ 𝒲 : Set (Set _), (∀ W₀ ∈ 𝒲, OptimalWithin D.IsWittSubspaceLePred2 μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def MatrixLinearNs1970 : Prop := ∀ g r M R (B : CoreArithmeticNs3622 g), ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → ArtinGaloisNs298.CombinatoricsGraphNs938 g r M R → MatrixLinearNs2200 B R → let Θ := artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M)
  (∀ (l : B.L r) x, ConvexMeasureNs1540 l x → CoreArithmeticNs3622.MatrixLinearNs466 l R → MatrixLinearNs1998 Θ (F R) (abelian_heights_le_lem_94 M (submoduleAbsDef l x))) ∧ ∀ V, MatrixLinearNs2372.F.Closed2 (B.X r) (polynomial_rings_iff_lem_218 Θ) V → MatrixLinearNs1998 Θ R V →
    {W | MatrixLinearNs2372.F.Optimal (B.X r) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M ⊥) V W}.Finite ∧ {W | MatrixLinearNs2372.F.Optimal (B.X r) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M ⊥) V W}.ncard ≤ F R ∧
      ∀ W, MatrixLinearNs2372.F.Optimal (B.X r) (polynomial_rings_iff_lem_218 Θ) (PolynomialRingsNs272 M ⊥) V W → MatrixLinearNs1998 Θ (F R) W
def IsMatrixLinearEqPred1836 : Prop := IsPolynomialRingsEqPred1482 → CoreArithmeticNs3820 (fun F S => IsIdealPrimeExistsPred32 F S ∧ IsPolynomialRingsExistsPred490 F S ∧ IsWittSubspaceEqPred242 F S) MatrixLinearNs1970
def MvpolyPolyAnalyticStruct4 : Prop := IsPolynomialRingsEqPred1054 fun n D μ₀ g r B _ e => ∀ R M Λ, IsMatrixExistsPred86 e R → ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → M ≤ R → e.IsComplexAnalyticIffPred M Λ → ∀ μ₁ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∃ k ≤ F R,
  ∃ (χ : OptimalSubvarieties.tensorLiouvilleDef_74 g r M × Fin ((S.C B.D).r M) → IsPolynomialRingsEqPred490 n ℚ) (f : _ → MixedShimura.MatrixLinearNs718 D μ₀ → ℂ), (∀ i, AbelianHeightsNs252 (F R) (χ i) ∧ IsForm D μ₀ Λ k (χ i) (f i)) ∧
    ∀ μ Y, IsFrame D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * artin_galois_exists_lem_240 (OptimalSubvarieties.co M) ((S.C B.D).θ M) (e.σ μ) i
def CoreArithmeticNs2850 : Prop := IsPolynomialRingsEqPred1054 fun _ _ _ g _ _ _ e => ∀ R N M Λ, IsMatrixExistsPred86 e R → ArtinGaloisNs298.ConvexMeasureSitesNs 9 g M → N * (F R).factorial ∣ M → e.IsComplexAnalyticIffPred M Λ →
  ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
def IsSubmoduleAbsLePred2 : Prop := IsPolynomialRingsEqPred1054 fun _ D μ₀ _ _ _ _ e => ∀ R (U : MatrixLinearNs1520 _), IsMatrixExistsPred86 e R → (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | AbelianHeightsNs252 R x} → (IsAbsExistsPred6 D μ₀ U).Nonempty → CoreArithmeticNs3622.MatrixLinearNs466 (e.IsSubmoduleAbsExistsPred58 U) (F R)
def IsMatrixLinearLePred38 : Prop := IsDiffExistsPred4 → IsMvpolyPolyIdealLePred22 → IsPolynomialRingsEqPred1482 → IsComplexAnalyticMemPred4 → ∀ F S, PolynomialRingsNs712 F → (∀ R, ContainsSpecialLinear R → F R ≤ ack 23 R) → PureShimuraBounds.ExplicitInequalities F S →
  IsCardSumExistsPred10 F → IsPolynomialRingsExistsPred502 F → IsPolynomialRingsLePred144 F S → MatrixLinearNs1970 F S → MvpolyPolyAnalyticStruct4 F S → CoreArithmeticNs2850 F → IsSubmoduleAbsLePred2 F → Heights
end MixedShimuraBounds.Q
