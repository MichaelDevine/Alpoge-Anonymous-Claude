import Proofs.WittVector.WittNumberFieldPlace2
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace15

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs409 AuxNs1135)

structure NumberFieldMvpolyStruct {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k B : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : 𝓞 F) :
    Prop where
  aux_sym_7170 : numberFieldFinrankLogDef_10 B F ≤ ρ * J
  small : ∀ g, aux_sym_2211 (c g) ≤ ρ * J
  size : ∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k
  aux_sym_3930 : aux_sym_636 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, aux_sym_636 c (z ∘ .inl) den * z (.inr l) = aux_sym_636 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ aux_sym_4393 M ≤ k * J

def mvpolyPrimeEvalDef_8 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), numberFieldFinrankLogDef_10 B F ≤ ρ * J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) → M ≠ 0 → aux_sym_4393 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p), IsUnit (σ M) ∧ k < p ∧
      mvpolyPrimeDef_17 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def AuxNs5867 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * aux_sym_4393 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k < p → IsUnit (s M) →
      aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def AuxNs2143 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ), ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num k B ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ aux_sym_4393 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k < p → IsUnit (s M) →
      AuxNs409 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def numberFieldDef_156 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : 𝓞 F) (X : ℝ), g ≠ 0 → 2 * aux_sym_7889 F ≤ X →
  ∃ a : 𝓞 F, aux_sym_2211 a ≤ X + 1 ∧ X - 1 ≤ aux_sym_4393 (1 + a * g)

def numberFieldTraceDef : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ δ : 𝓞 F, δ ≠ 0 ∧ aux_sym_2211 δ ≤ 3 * aux_sym_7889 F ∧
  ∀ x : F, (∀ y : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F (x * y) = m) → ∃ x' : 𝓞 F, (x' : F) = δ * x

def matrixDetSumDef_8 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, aux_sym_2211 (y i) ≤ Y) →
    L + Y + C * aux_sym_7889 F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * aux_sym_7889 F ∧
      aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_2211 (v b i) ≤ 2 * Real.log w

abbrev auxDef_117 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 3 ⊕ μ ⊕ μ × μ × Bool

def mvpolyDef_41 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Unit ⊕ μ × μ → MvPolynomial (auxDef_117 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl _) => X (.inr (.inl 1)) - (1 + X (.inr (.inl 0)) * rename (.inl ∘ .inl) den ^ E)
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 2)) * X (.inr (.inr (.inr (b, i, false)))))

def auxDef_9153 {α β μ : Type} (u : α) : ℕ → auxDef_117 α β μ
  | 0 => .inr (.inl 1)
  | 1 => .inl (.inl u)
  | _ => .inr (.inl 2)

def auxDef_303 (a G : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | _ => G

def AuxNs5276 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (AuxNs265 p)) (num : β → MvPolynomial α (AuxNs265 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : auxDef_117 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → AuxNs2862 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + G) * s ≤ γ 2 → ∀ x : auxDef_117 α β μ → AuxNs265 p,
      mvpolyPrimeDef_17 p n 3 k' x (mvpolyDef_41 den num e E mon) (auxDef_9153 u) (auxDef_303 a G) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def numberFieldPlaceFinrankDef_59 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ζ : Type) [Fintype ζ] (z : ζ → F) (ν : ℝ),
  ∑ i, ht (z i) + 2 * aux_sym_7889 F ≤ ν → ∃ (n : Bool → 𝓞 F) (w : Bool → ζ → 𝓞 F),
    (∀ s, n s ≠ 0 ∧ aux_sym_2211 (n s) ≤ ν ∧ ∀ i, (w s i : F) = n s * z i ∧ aux_sym_2211 (w s i) ≤ ν) ∧
    (∀ v : InfinitePlace F, (∀ i, v (z i) ≤ 1) → ν - 2 ≤ Real.log (v (n true : F))) ∧
    ∀ S : Finset (FinitePlace F), (∀ v ∈ S, ∀ i, v (z i) ≤ 1) →
      ∑ v ∈ S, -Real.log (v (n false : F)) ≤ finrank ℚ F * (2 * aux_sym_7889 F)

def numberFieldPlaceCardDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ y : φ → 𝓞 F, (∀ f, aux_sym_2211 (y f) ≤ (Fintype.card φ + 2) * aux_sym_7889 F) ∧
    ∀ (v : InfinitePlace F) f, v (x f) ≤ v (∑ f', y f' * x f')

def numberFieldPlaceFinsetDef : Prop := ∀ (F : Type) [Field F] [NumberField F] (φ : Type) [Fintype φ] (x : φ → F),
  ∃ (g : φ → 𝓞 F) (U M μ : 𝓞 F), U ≠ 0 ∧ M ≠ 0 ∧ aux_sym_2211 M ≤ 4 * aux_sym_7889 F ∧
    (∀ a ∈ U :: μ :: (Finset.univ.toList.map g), aux_sym_2211 a ≤ ∑ f, ht (x f) + (Fintype.card φ + 5) * aux_sym_7889 F) ∧
    (M : F) = U * (∑ f, g f * x f + μ) ∧ ∀ (w : FinitePlace F) f, w (U * x f) ≤ 1

def AuxNs278 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_7889 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ aux_sym_2211 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ aux_sym_2211 (w f s i) ≤ ν) ∧
      (∀ f, aux_sym_2211 (y f) ≤ ν' ∧ aux_sym_2211 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ aux_sym_2211 U ≤ N * J ∧ M ≠ 0 ∧
      aux_sym_2211 M ≤ N * aux_sym_7889 F ∧ aux_sym_2211 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      ν' + A * ν + numberFieldPlaceLogDef_2 β a b / finrank ℚ F ≤ aux_sym_4393 U + N * aux_sym_7889 F

def auxDef_5975 : Prop := numberFieldDef_42 → (∃ B, auxDef_14062 B) → mvpolyPrimeEvalDef_8
def AuxNs2859 : Prop := numberFieldPlaceProdDef_2 → numberFieldDef_156
def AuxNs2223 : Prop := numberFieldPlaceProdDef_3 → numberFieldTraceDef
def auxDef_8638 : Prop := numberFieldTraceDef → numberFieldPlaceDef_8 → matrixDetSumDef_8
def auxDef_3676 : Prop := AuxNs210 → AuxNs5276
def auxDef_9093 : Prop := numberFieldDef_42 → aux_sym_309.numberFieldPlaceDef_4 → aux_sym_309.numberFieldMvpolyCoeffDef_6 → mvpolyPrimeEvalDef_8 → AuxNs5276 →
  numberFieldDef_156 → matrixDetSumDef_8 → AuxNs5867
def auxDef_11634 : Prop := numberFieldDef_42 → aux_sym_309.wittMvpolyPrimeDef_38 → aux_sym_309.numberFieldMvpolyCoeffDef_6 → AuxNs5867 → AuxNs2143
def AuxNs1428 : Prop := numberFieldPlaceProdDef_3 → numberFieldPlaceFinrankDef_59
def auxDef_8126 : Prop := numberFieldPlaceProdDef_2 → numberFieldPlaceCardDef
def AuxNs5813 : Prop := numberFieldPlaceProdDef_2 → numberFieldPlaceProdDef_3 → numberFieldPlaceFinsetDef
def auxDef_11852 : Prop := numberFieldPlaceFinrankDef_59 → numberFieldPlaceCardDef → numberFieldPlaceFinsetDef → AuxNs278
def auxDef_7236 : Prop := numberFieldDef_42 → aux_sym_309.numberFieldPlaceDef_4 → AuxNs2143 → AuxNs278 → aux_sym_309.polyDef_50 →
  aux_sym_309.AuxNs6365 → AuxNs866 → auxDef_239 (· = 1)

end aux_sym_5167.aux_sym_10058.aux_sym_5681
