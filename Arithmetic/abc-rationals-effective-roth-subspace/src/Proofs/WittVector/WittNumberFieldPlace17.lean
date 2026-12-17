import Proofs.NumberField.NumberFieldPlaceMvpoly122
import Proofs.WittVector.WittNumberFieldPlace18

noncomputable section
namespace aux_sym_4781.AuxNs508

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module _root_.aux_sym_4157
    aux_sym_5681.aux_sym_309
open Fintype (card)
variable (G : ℕ → ℕ)

def auxDef_1466 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : AuxNs3197 γ ι ζ φ) : Prop :=
  aux_sym_5167.V.aux_sym_7037.aux_sym_388 g 𝒜.D ∧ aux_sym_5167.V.aux_sym_7037.AuxNs4315 g 𝒜.W ∧
    (∀ f i, aux_sym_5167.V.aux_sym_7037.AuxNs4315 g (𝒜.z f i)) ∧ ∀ f, aux_sym_5167.V.aux_sym_7037.AuxNs4315 g (𝒜.β f)

def numberFieldPlaceMvpolyDef_31 {γ σ ν ζ φ : Type} (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → mvpolyIdealAevalDef_2 I c → (∀ g, ht (c g) ≤ ρ * J) →
      (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → aux_sym_416 c t 𝒜.D ≠ 0 → mvpolyPolyEvalDef_8 c t ϑ 𝒜.W = 0 →
      (∀ f, mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i,
        w (mvpolyPolyEvalDef_8 c t ϑ (𝒜.z (b w) i) / aux_sym_416 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i,
        v (mvpolyPolyEvalDef_8 c t ϑ (𝒜.z (a v) i) / aux_sym_416 c t 𝒜.D) ≤ 1) →
      δ * J ≤ numberFieldPlaceLogDef_2
          (fun f => mvpolyPolyEvalDef_8 c t ϑ (𝒜.β f) / aux_sym_416 c t 𝒜.D) a b →
      mvpolyDef_267 e (r * J) fun l => t (.inl l)

def _root_.aux_sym_5167.V.aux_sym_7037.AuxNs207.mvpolyPolyIdealDef_12 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
    (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ)
    (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.AuxNs6535 I → 𝒜.AuxNs664 I n k e →
    n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g →
    auxDef_1466 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ numberFieldPlaceMvpolyDef_31 𝒜 I d e δ C r ρ

def wittMvpolyPrimeDef_23 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ),
  den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aux_sym_8528.coeffDef_10 p K n (β := β) den ≠ 0 →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  auxDef_2253 p K n den num e u τ γ κ k →
    AuxNs2862 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def numberFieldMvpolyRingHomDef_16 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g →
  aux_sym_5167.V.aux_sym_7037.aux_sym_388 g den →
  (∀ l, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1) * J ≤ a * aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      aux_sym_8528.coeffDef_10 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ'
        a a' κ E k) →
    numberFieldMvpolyCoeffDef_4 κ (r * J) fun i => z (.inl (e i))

def wittNumberFieldMvpolyDef_3 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
    [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
  (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g →
  aux_sym_5167.V.aux_sym_7037.aux_sym_388 g den →
  (∀ l, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' →
    (d * γ' + 1 / k) * J ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      auxDef_2253 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ
        γ' κ k) →
    numberFieldMvpolyCoeffDef_4 κ (r * J) fun i => z (.inl (e i))

def wittNumberFieldMvpolyDef_20 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
    0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ),
    aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ ρ * J → (∀ l, aux_sym_5167.aux_sym_349.aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_5167.aux_sym_349.aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_5167.aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → aux_sym_5167.aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) ∧
      ∀ Q ∈ aux_sym_5167.null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (u j, i))) ^ g j) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def submodulePrimeFinsetDef_2 : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (aux_sym_8528.auxDef_4972 K n ι)) (g : aux_sym_8528.auxDef_4972 K n ι)
  (h ℓ t w v : Fin d → aux_sym_8528.auxDef_4972 K n ι), g ∈ submoduleDef_45 p _ K 1 c →
  (∀ i, h i ∈ submoduleDef_45 p _ K 1 c ∧ ℓ i ∈ submoduleDef_45 p _ K 1 c ∧ t i ∈ submoduleDef_45 p _ K 1 c ∧ w i ∈ submoduleDef_45 p _ K 1 c ∧
    v i ∈ submoduleDef_45 p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → aux_sym_8528.auxDef_4972 K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ submoduleDef_45 p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * submoduleDef_45 p _ K 1 k

def numberFieldMatrixDetDef_23 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
    C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (y i) ≤ Y) → L + Y + C * aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, aux_sym_5167.aux_sym_349.aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
      (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      aux_sym_5167.aux_sym_349.aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (v b i) ≤ 2 * Real.log w

def numberFieldMvpolyCoeffDef_5 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ),
    aux_sym_5167.V.aux_sym_7037.aux_sym_388 g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L →
    (∀ j, aux_sym_5167.aux_sym_349.aux_sym_2211 (c j) ≤ L) →
    (∀ a, aux_sym_5167.aux_sym_349.aux_sym_2211 ((specialize c f).coeff a) ≤ G g * L) ∧
    ∀ x : α → 𝓞 F, (∀ l, aux_sym_5167.aux_sym_349.aux_sym_2211 (x l) ≤ L) → aux_sym_5167.aux_sym_349.aux_sym_2211 (aux_sym_416 c x f) ≤ G g * L

def numberFieldFinrankDef_111 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ aux_sym_5167.aux_sym_17 m + G (finrank ℚ F) * aux_sym_5167.aux_sym_349.aux_sym_7133 F

def mvpolyMatrixDetDef_20 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n →
    ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
    [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K))
    (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : auxDef_3118 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, AuxNs2862 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1),
        ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : aux_sym_3628 p (auxDef_3118 α β μ × Fin d) K,
      (∀ Q ∈ aux_sym_5167.null (ι := auxDef_3118 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d)
          (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C)
          (fun l => aux_sym_3790 p (fun _ : auxDef_3118 α β μ × Fin d => n) K (l, q.2))
          (mvpolyDef_41 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, aux_sym_2528 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) *
        x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def numberFieldPlaceFinrankDef_58 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ),
    card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_5167.aux_sym_349.aux_sym_7133 F ≤ J →
    (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (n f s) ≤ ν ∧
        ∀ i, (w f s i : F) = n f s * z f i ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (w f s i) ≤ ν) ∧
      (∀ f, aux_sym_5167.aux_sym_349.aux_sym_2211 (y f) ≤ ν' ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 U ≤ N * J ∧ M ≠ 0 ∧
      aux_sym_5167.aux_sym_349.aux_sym_2211 M ≤ N * aux_sym_5167.aux_sym_349.aux_sym_7133 F ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 μ ≤ N * J ∧
      ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + numberFieldPlaceLogDef_2 β a b ≤ aux_sym_5167.aux_sym_17 (Algebra.norm ℤ U) + N * aux_sym_5167.aux_sym_349.aux_sym_7133 F

def polyCardDef_2 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ]
    (𝒜 : AuxNs3197 γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → auxDef_1466 g 𝒜 →
  ∃ den cof num, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g) den ∧ aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g) cof ∧
    (∀ l, aux_sym_5167.V.aux_sym_7037.aux_sym_388 (G g) (num l)) ∧ AuxNs5676 𝒜 A e den cof num

def wittMvpolyPolyDef_7 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : AuxNs3197 γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 →
  AuxNs5676 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → auxDef_1466 g 𝒜 →
  aux_sym_5167.V.aux_sym_7037.aux_sym_388 g den → aux_sym_5167.V.aux_sym_7037.aux_sym_388 g cof →
  (∀ l, aux_sym_5167.V.aux_sym_7037.aux_sym_388 g (num l)) →
  ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → aux_sym_8528.auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n σ)
      (R : Fin m → φ → aux_sym_8528.auxDef_4972 (aux_sym_1256.aux_sym_7932 p) n ζ)
      (h : MvPolynomial σ (aux_sym_1256.aux_sym_7932 p)), h ≠ 0 → h.totalDegree ≤ e →
      aux_sym_2528 p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧
      ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k ∧ 𝒜.auxDef_3387 p n c f (Q i) (R i f)) →
    ∀ (τ : aux_sym_758 (σ ⊕ ν) φ ⊕ optionDef_102 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s →
      (∀ f, τ (.inl (aux_sym_758.aux_decl_360 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g,
      auxDef_2253 p _ n (specialize c' den) (fun l => specialize c' (num l)) aux_sym_758.aux_sym_167
        (.inr (.inr 0)) τ (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def auxDef_9420 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → cardDef_117 G →
    wittNumberFieldMvpolyDef_20 G'
def auxDef_12885 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → submodulePrimeFinsetDef_2 G'
def auxDef_9594 : Prop := aux_sym_8528.wittMvpolyPrimeDef_3 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' →
    submodulePrimeFinsetDef_2 G → mvpolyMatrixDetDef_20 G'
def auxDef_5430 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → numberFieldMvpolyCoeffDef_5 G'
def auxDef_2603 : Prop := matrixDetCardDef → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' →
  numberFieldFinrankDef_111 G' ∧ numberFieldMatrixDetDef_23 G'
def auxDef_13902 : Prop := numberFieldPlaceFinrankDef_87 → ∀ G G', aux_sym_5167.V.aux_sym_7037.AuxNs156 1 G G' →
    wittNumberFieldMvpolyDef_20 G → mvpolyMatrixDetDef_20 G → numberFieldMatrixDetDef_23 G →
    numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_16 G'
def auxDef_11410 : Prop := aux_sym_8528.wittMvpolyPrimeDef_3 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' →
    wittMvpolyPrimeDef_23 G'
def auxDef_6001 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → wittMvpolyPrimeDef_23 G →
    numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_16 G → wittNumberFieldMvpolyDef_3 G'
def auxDef_6845 : Prop := numberFieldPlaceFinrankDef_87 → numberFieldFinrankLogDef_115 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' →
    numberFieldFinrankDef_111 G → numberFieldPlaceFinrankDef_58 G'
def auxDef_1592 : Prop := ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' → polyCardDef_2 G'
def auxDef_1938 : Prop := aux_sym_8528.wittMvpolyPrimeDef_3 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' →
    numberFieldMvpolyCoeffDef_5 G → wittMvpolyPolyDef_7 G'
def auxDef_12690 : Prop := numberFieldFinrankLogDef_115 → ∀ G G', aux_sym_5167.V.aux_sym_7037.Lift G G' →
    wittNumberFieldMvpolyDef_3 G → numberFieldPlaceFinrankDef_58 G → polyCardDef_2 G → wittMvpolyPolyDef_7 G →
    numberFieldMvpolyCoeffDef_5 G → aux_sym_5167.V.aux_sym_7037.numberFieldSumDef_3 G → aux_sym_5167.V.aux_sym_7037.AuxNs207.mvpolyPolyIdealDef_12 G' (· = 1)

end aux_sym_4781.AuxNs508
