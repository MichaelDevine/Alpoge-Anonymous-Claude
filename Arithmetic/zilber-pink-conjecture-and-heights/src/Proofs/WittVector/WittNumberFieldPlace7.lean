import Proofs.NumberField.NumberFieldPlaceMvpoly24
import Proofs.WittVector.WittNumberFieldMvpoly25

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs409 AuxNs1135 aux_sym_311 auxDef_230 AuxNs5676)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open Fintype (card)

def auxDef_12658 : Prop := ∀ (a : ℕ) (G G' : ℕ → ℕ), AuxNs57 a G G' → ∀ s n k c N : ℕ, n ≤ a → k ≤ s → c ≤ s →
  N ≤ G (aux_sym_7037.AuxNs207.AuxNs3555.auxDef_3738 G (s + a) + (s + a) + n * k) →
  G (G (G (s + n * k) + (s + a)) + N + (s + a + 1) ^ 4 + G (s + n * k) + 8 * (s + a + 1) ^ 2) +
    (c + 3 + (4 * N + 1) * s + 1) ≤ G' s

def wittNumberFieldPlaceDef : Prop := numberFieldDef_42 → AuxNs866 →
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e k' K B B' N : ℕ)
    (den cof : MvPolynomial (Option γ ⊕ aux_sym_311 (σ ⊕ ν) φ) ℤ)
    (num : auxDef_230 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_311 (σ ⊕ ν) φ) ℤ) (δ C H r ρ ρ' : ℝ),
  AuxNs5676 𝒜 (n * k) e den cof num →
  (∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c, AuxNs1139 I c → wittMvpolyAlgHomDef_3 𝒜 p n k e c) →
  (Nonempty φ → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), (∀ g, c' (some g) = c' none * c g) → wittMvpolyAlgHomDef_3 𝒜 p n k e c →
    ∀ (τ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (aux_sym_311.aux_decl_360 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ K, AuxNs409 p _ n (specialize c' den) (fun l => specialize c' (num l)) aux_sym_311.aux_sym_167 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k'') →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_7889 F ≤ J → (∀ f i, ht (z f i) ≤ H * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ H * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n' : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (h_step_20693 ν₁ : ℝ),
      (∀ f s, n' f s ≠ 0 ∧ aux_sym_2211 (n' f s) ≤ h_step_20693 ∧ ∀ i, (w f s i : F) = n' f s * z f i ∧ aux_sym_2211 (w f s i) ≤ h_step_20693) ∧
      (∀ f, aux_sym_2211 (y f) ≤ ν₁ ∧ aux_sym_2211 (g f) ≤ N * J) ∧ h_step_20693 ≤ N * J ∧ ν₁ ≤ N * J ∧ U ≠ 0 ∧ aux_sym_2211 U ≤ N * J ∧ M ≠ 0 ∧
      aux_sym_2211 M ≤ N * aux_sym_7889 F ∧ aux_sym_2211 μ ≤ N * J ∧ ∑ f, (y f : F) * n' f true ^ (n * k) / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n' f true ^ (n * k) / β f =
        U * (∑ f, (g f : F) * n' f false ^ (n * k) / β f + μ * ∑ f, (y f : F) * n' f true ^ (n * k) / β f) ∧
      ν₁ + (n * k : ℕ) * h_step_20693 + numberFieldPlaceLogDef_2 β a b / finrank ℚ F ≤ aux_sym_4393 U + N * aux_sym_7889 F) →
  (∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : Option γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num k' B ρ' J c z τ M → 0 ≤ γ' → (γ' + 1 / k') * J ≤ aux_sym_4393 (z (.inl (.inr (.inr 0)))) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k' < p → IsUnit (s M) →
      AuxNs409 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) aux_sym_311.aux_sym_167 (.inr (.inr 0))
        τ γ' e k') →
    AuxNs1135 e (r * J) fun i => z (.inl (aux_sym_311.aux_sym_167 i))) →
  (∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F), 1 ≤ J →
    (∀ g, ht (c g) ≤ J) → (∀ l, ht (t l) ≤ C * J) → ht ϑ ≤ C * J →
    (∀ f i, ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z f i) / aux_sym_636 c t 𝒜.D) ≤ H * J) ∧
      ∀ f, ht (mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) ≤ H * J) →
  0 < B' → B ≤ B' → K ≤ k' → k + 1 ≤ k' → N ≤ k' → (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' → card γ + 2 ≤ k' → 2 ≤ k' * δ →
  0 < ρ → ρ ≤ 1 → (card γ + 2) * ρ ≤ ρ' → 4 * N * ρ ≤ δ →
  AuxNs3439.numberFieldPlaceMvpolyDef_31 𝒜 I e B' δ C r ρ

def auxDef_1293 : Prop := auxDef_12658 → wittNumberFieldPlaceDef → auxDef_1733

theorem aux_lem_2622 (levels : auxDef_12658) (conclusion : wittNumberFieldPlaceDef)
    (parts : auxDef_1293) : auxDef_1733 :=
  parts levels conclusion

end aux_sym_5167.AuxNs108
