import Proofs.NumberField.NumberFieldPlaceMvpolyDefs

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs6557
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349 aux_sym_5167.aux_sym_10058
  aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_309 (AuxNs2862)

def numberFieldMatrixDetDef_12 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ],
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, aux_sym_2211 (y i) ≤ Y) →
    L + Y + 20 * (Fintype.card μ + 1) * aux_sym_7889 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + 20 * (Fintype.card μ + 1) * aux_sym_7889 F ∧
      aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_2211 (v b i) ≤ 2 * Real.log w

def mvpolyMatrixDetDef_20 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∀ G k' : ℕ,
  16 * (a + a' + κ + E + k + N + G + 4) ^ 3 ≤ k' →
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (AuxNs265 p)) (num : β → MvPolynomial α (AuxNs265 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : auxDef_117 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → AuxNs2862 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t ≤ γ 0 → γ' ≤ γ 1 →
    ((E + 1) * (N + 1) * (κ + 1) * (a' + 1) : ℕ) * t + (a' + G) * s ≤ γ 2 → ∀ x : auxDef_117 α β μ → AuxNs265 p,
      mvpolyPrimeDef_17 p n 3 k' x (mvpolyDef_41 den num e E mon) (auxDef_9153 u) (auxDef_303 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def cardDef_87 (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ) : ℕ :=
  ⌈100 * (A + 2) * ((Fintype.card ζ + Fintype.card φ + 2 : ℕ) : ℝ) ^ 2 * (max C 0 + 1)⌉₊

def numberFieldPlaceFinrankDef_58 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ),
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_7889 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ aux_sym_2211 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ aux_sym_2211 (w f s i) ≤ ν) ∧
      (∀ f, aux_sym_2211 (y f) ≤ ν' ∧ aux_sym_2211 (g f) ≤ cardDef_87 ζ φ A C * J) ∧ ν ≤ cardDef_87 ζ φ A C * J ∧
      ν' ≤ cardDef_87 ζ φ A C * J ∧ U ≠ 0 ∧ aux_sym_2211 U ≤ cardDef_87 ζ φ A C * J ∧ M ≠ 0 ∧
      aux_sym_2211 M ≤ cardDef_87 ζ φ A C * aux_sym_7889 F ∧ aux_sym_2211 μ ≤ cardDef_87 ζ φ A C * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + numberFieldPlaceLogDef_2 β a b / finrank ℚ F ≤ aux_sym_4393 U + cardDef_87 ζ φ A C * aux_sym_7889 F

def AuxNs3437 : Prop := numberFieldTraceDef → numberFieldPlaceDef_8 → numberFieldMatrixDetDef_12
def auxDef_7171 : Prop := AuxNs210 → mvpolyMatrixDetDef_20
def AuxNs4001 : Prop := numberFieldPlaceFinrankDef_59 → numberFieldPlaceCardDef → numberFieldPlaceFinsetDef → numberFieldPlaceFinrankDef_58

end aux_sym_5167.AuxNs105.AuxNs6557
