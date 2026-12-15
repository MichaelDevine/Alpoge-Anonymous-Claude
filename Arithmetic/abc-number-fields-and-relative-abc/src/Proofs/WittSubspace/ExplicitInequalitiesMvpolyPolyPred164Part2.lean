import Proofs.WittSubspace.PolynomialRingsNs52CoversMvpolyPolyExists
import Proofs.WittSubspace.WittSubspaceNs612DescentMvpolyPolyIdealPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open AbcStatement (ht)
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)
open Arithmetic2.V.WittSubspaceNs60 (specialize WittSubspaceNs468 AbelianHeightsStateNs CoreArithmeticNs596)
open Arithmetic2.V.CoreArithmeticNs174 (WittSubspaceNs76 IsMvpolyPolyPropPred184)
open Arithmetic2.V.EffectiveForm (Bounded2 PolynomialRingsNs1628 IsSumLePred28)
open Fintype (card)

def IsMvpolyPolyPropPred164 {γ σ ν ζ φ : Type} (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
    (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    mvpolyPolyIdealDef_30 B F ≤ ρ * J → MatrixLinearNs402 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → abelianHeightsDef_36 c t 𝒜.D ≠ 0 → mvpolyPolyDef_1352 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyDef_1352 c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (mvpolyPolyDef_1352 c t ϑ (𝒜.z (b w) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (mvpolyPolyDef_1352 c t ϑ (𝒜.z (a v) i) / abelianHeightsDef_36 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ infPlaceFinPlaceDef_2 (fun f => mvpolyPolyDef_1352 c t ϑ (𝒜.β f) / abelianHeightsDef_36 c t 𝒜.D) a b →
    IsMvpolyPolyExistsPred246 e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def IsMvpolyPolyExistsPred218 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
    (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
      (∀ l, Bounded2 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
      coeffDef_64 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      WittSubspaceNs468 p _ n (specialize (s ∘ c) den)
          (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def WittSubspaceNs152 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → Bounded2 g den →
      (∀ l, Bounded2 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ)
      (c : γ → 𝓞 F) z τ M,
    MvpolyPolyStruct200 den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ logNorm (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* WittSubspaceNs46 p), k < p → IsUnit (s M) →
      AbelianHeightsStateNs p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    CoreArithmeticNs596 κ (r * J) fun i => z (.inl (e i))

def MatrixDetLogStruct2 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
      (∀ i, logHeightFinrankDef_2 (y i) ≤ Y) →
    L + Y + C * finrankLogDef_14 F ≤ Real.log w →
        (∀ c : μ → 𝓞 F, (∀ i, logHeightFinrankDef_2 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠
        0 ∧ ∀ b i,
      logHeightFinrankDef_2 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * finrankLogDef_14 F ∧
      logHeightFinrankDef_2 (t b) ≤ 2 * Real.log w ∧ logHeightFinrankDef_2 (v b i) ≤ 2 * Real.log w

def IsMvpolyPolyPrimeExistsPred60 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤
    G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (WittSubspaceNs46 p)) (num : β → MvPolynomial α (WittSubspaceNs46 p)) (e : σ → α) (u : α)
    (mon : μ → σ →₀ ℕ)
    (τ : MvpolyPolyAbsStruct α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N →
        Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
        WittSubspaceNs468 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : MvpolyPolyAbsStruct α β μ → WittSubspaceNs46 p,
      IsMvpolyPolyPropPred136 p n 3 k' x (mvpolyPolyAbsDef_8 den num e E mon) (IsAbsPropPred38 u) (IsAbsPropPred4 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den *
          (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def InfPlaceFinPlaceStruct8 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ),
    card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), finrankLogDef_14 F ≤ J →
        (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ logHeightFinrankDef_2 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ logHeightFinrankDef_2 (w f s i) ≤ ν) ∧
      (∀ f, logHeightFinrankDef_2 (y f) ≤ ν' ∧ logHeightFinrankDef_2 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ logHeightFinrankDef_2 U ≤
          N * J ∧ M ≠ 0 ∧
      logHeightFinrankDef_2 M ≤ N * finrankLogDef_14 F ∧ logHeightFinrankDef_2 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + infPlaceFinPlaceDef_2 β a b / finrank ℚ F ≤ logNorm U + N * finrankLogDef_14 F

def IsMvpolyPolyIdealLtPred4 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : CombinatoricsGraphNs30 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.ArtinGaloisNs90 I → CombinatoricsGraphNs30.WittMvpolyPolyStruct34 E τ →
      CombinatoricsGraphNs30.CoreArithmeticValuesNs 𝒜 M τ ℬ →
    IsMvpolyPolyPropPred164 ℬ I e B δ C r ρ → IsMvpolyPolyPropPred164 𝒜 I e B δ C r ρ

def PolynomialRingsNs270 : Prop := WittSubspaceStruct50 → ∀ G G', EffectiveForm.Lift G G' → EffectiveForm.PolynomialRingsNs52.IsWittMvpolyPolyExistsPred24 G →
  EffectiveForm.PolynomialRingsNs52.MvpolyPolyCoeffStruct52 G → IsMvpolyPolyExistsPred218 G → WittSubspaceNs152 G'

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
