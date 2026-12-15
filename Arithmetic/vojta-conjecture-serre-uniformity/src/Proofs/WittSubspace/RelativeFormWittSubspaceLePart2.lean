import Proofs.WittSubspace.RelativeFormWittSubspaceStruct94
import Proofs.WittSubspace.PolynomialRingsNs52HeightWittSubspaceLe

noncomputable section
namespace Arithmetic2.RelativeForm
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open AbcStatement (ht)
open Arithmetic2.V.WittSubspaceNs60 (specialize AbelianHeightsStateNs CoreArithmeticNs596 WittSubspaceNs64 WittSubspaceStruct6 CoreArithmeticNs3336)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open Fintype (card)

def IsWittSubspaceLePred184 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), CoreArithmeticNs24 a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (EffectiveForm.PolynomialRingsNs52.WittSubspaceHeightNs2.IsWittSubspaceLePred62 G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def IsMvpolyPolyIdealLtPred18 : Prop := WittSubspaceStruct50 → WittSubspaceNs136 →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ WittSubspaceNs64 (σ ⊕ ν) φ) ℤ)
    (num : WittSubspaceStruct6 ζ φ → MvPolynomial (Option γ ⊕ WittSubspaceNs64 (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  CoreArithmeticNs3336 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, MatrixLinearNs402 I c → IsWittPrimePropPred2 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p))
    (c : γ → WittVector p (MatrixLinearNs370.AlgClosureLoc6 p)), (∀ g, c' (some g) = c' none * c g) → IsWittPrimePropPred2 𝒜 p n k e c →
    ∀ (τ : WittSubspaceNs64 (σ ⊕ ν) φ ⊕ WittSubspaceStruct6 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (WittSubspaceNs64.mvpolyPolyDerivDef_4 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, AbelianHeightsStateNs p _ n (specialize c' den) (fun l => specialize c' (num l)) WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrankLogDef_14 F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (h_step_hyp_23374 ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ logHeightFinrankDef_2 (n' f s) ≤ h_step_hyp_23374 ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ logHeightFinrankDef_2 (w f s i) ≤ h_step_hyp_23374) ∧
      (∀ f, logHeightFinrankDef_2 (y f) ≤ ν₁ ∧ logHeightFinrankDef_2 (g f) ≤ N * J) ∧ h_step_hyp_23374 ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ logHeightFinrankDef_2 U ≤ N * J ∧ M ≠ 0 ∧
      logHeightFinrankDef_2 M ≤ N * finrankLogDef_14 F ∧ logHeightFinrankDef_2 μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * h_step_hyp_23374 + infPlaceFinPlaceDef_2 β a b / finrank ℚ F ≤ logNorm U + N * finrankLogDef_14 F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ logNorm (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k' < p → IsUnit (s M) →
      AbelianHeightsStateNs p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) WittSubspaceNs64.wittSubspaceDef_16 (.inr (.inr 0))
        τ γ' e k') →
    CoreArithmeticNs596 e (r * J) fun i => z (.inl (WittSubspaceNs64.wittSubspaceDef_16 i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (mvpolyPolyDef_1352 c t ϑ (𝒜.z f i) / abelianHeightsDef_36 c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  ExplicitInequalities.IsMvpolyPolyPropPred164 𝒜 I e B' δ C r ρ

def IsWittSubspaceEqPred126 : Prop := IsWittSubspaceLePred184 → IsMvpolyPolyIdealLtPred18 → IsWittSubspaceEqPred180

theorem witt_subspace_prop_lem_90 (levels : IsWittSubspaceLePred184) (conclusion : IsMvpolyPolyIdealLtPred18)
    (parts : IsWittSubspaceEqPred126) : IsWittSubspaceEqPred180 :=
  parts levels conclusion

end Arithmetic2.RelativeForm
