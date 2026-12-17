import Proofs.WittVector.WittNumberFieldPlace
import Proofs.NumberField.NumberFieldPlaceMvpolyDefs

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_4157 (ht)
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs2862 AuxNs409 AuxNs1135)
open aux_sym_5167.V.aux_sym_286 (aux_sym_371 wittMvpolyIdealDef_13)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 AuxNs4843 numberFieldSumDef_3)
open Fintype (card)

def numberFieldPlaceMvpolyDef_31 {γ σ ν ζ φ : Type} (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (e B : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F]
    (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
    numberFieldFinrankLogDef_10 B F ≤ ρ * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
    ht ϑ ≤ C * J → aux_sym_636 c t 𝒜.D ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝒜.W = 0 → (∀ f, mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) ≠ 0) →
    (∀ (w : FinitePlace F) i, w (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (b w) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (mvpolyPolyEvalDef_14 c t ϑ (𝒜.z (a v) i) / aux_sym_636 c t 𝒜.D) ≤ 1) →
    δ * finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_14 c t ϑ (𝒜.β f) / aux_sym_636 c t 𝒜.D) a b →
    mvpolyDef_257 e (r * J) fun l => t (.inl l)

variable (G : ℕ → ℕ)

def mvpolyPolyIdealDef_12 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.AuxNs454 I →
    𝒜.AuxNs664 I n k e → n + k + e + card γ + card σ + card ν + card ζ + card φ ≤ g → aux_sym_7037.AuxNs207.AuxNs3237 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ numberFieldPlaceMvpolyDef_31 𝒜 I e (G g) δ C r ρ

def numberFieldMvpolyRingHomDef : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), numberFieldFinrankLogDef_10 (G (card ι + card κ + n + s + k)) F ≤ ρ * J →
    (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_4393 (z (u j)) / J)) → M ≠ 0 → aux_sym_4393 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* AuxNs265 p), IsUnit (σ M) ∧ k < p ∧
      mvpolyPrimeDef_17 p n s k (fun l => σ (z l)) (fun i => MvPolynomial.map σ (r i)) u g τ γ

def numberFieldMvpolyRingHomDef_16 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k a a' κ E g : ℕ) (r : ℝ), 0 < n →
  n + k + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → aux_sym_388 g den → (∀ l, aux_sym_388 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1) * J ≤ a * aux_sym_4393 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k < p → IsUnit (s M) →
      aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def AuxNs976 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + κ + card γ + card α + card β + card σ ≤ g → aux_sym_388 g den → (∀ l, aux_sym_388 g (num l)) →
  1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ ∀ (F : Type) [Field F] [NumberField F] (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    NumberFieldMvpolyStruct den num k (G g) ρ J c z τ M → 0 ≤ γ' → (γ' + 1 / k) * J ≤ aux_sym_4393 (z (.inl u)) →
    (∀ (p : ℕ) [Fact p.Prime] (s : 𝓞 F →+* AuxNs265 p), k < p → IsUnit (s M) →
      AuxNs409 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def numberFieldMatrixDetDef_12 : Prop := ∀ (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F] (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L → (∀ i, aux_sym_2211 (y i) ≤ Y) →
    L + Y + C * aux_sym_7889 F ≤ Real.log w → (∀ c : μ → 𝓞 F, (∀ i, aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L + C * aux_sym_7889 F ∧
      aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_2211 (v b i) ≤ 2 * Real.log w

def mvpolyMatrixDetDef_20 : Prop := ∀ (N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ, ∀ k' ≥ G (N + n + k + a + a' + κ + E + Γ),
  ∀ (p : ℕ) [Fact p.Prime] (α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : MvPolynomial α (AuxNs265 p)) (num : β → MvPolynomial α (AuxNs265 p)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ)
    (τ : auxDef_117 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ), den.totalDegree ≤ N → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ l, 0 ≤ τ l) → (∀ l, τ (.inl l) ≤ t) →
    (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) → AuxNs2862 p _ n den num e u (τ ∘ .inl) γ' a a' κ E k →
    c₀ * t ≤ γ 0 → γ' ≤ γ 1 → c₀ * t + (a' + Γ) * s ≤ γ 2 → ∀ x : auxDef_117 α β μ → AuxNs265 p,
      mvpolyPrimeDef_17 p n 3 k' x (mvpolyDef_41 den num e E mon) (auxDef_9153 u) (auxDef_303 a Γ) τ γ →
      (eval (fun l => x (.inl (.inl l))) den * (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det).coeff 0 = 0

def numberFieldPlaceFinrankDef_58 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (A g₀ : ℕ) (C : ℝ), card ζ + card φ + A ≤ g₀ → C ≤ g₀ →
  ∃ N ≤ G g₀,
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

def numberFieldPlaceMvpolyDef_33 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (n k g : ℕ) (C : ℝ), mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 → 0 < n → n + k ≤ g → C ≤ g →
    ∃ e ≤ G g, ∀ (𝒞 : Set (aux_sym_371 Φ B s)) (l D p₀ g' : ℕ) (C' r : ℝ), g + l + D + p₀ ≤ g' → C' ≤ g' → 1 ≤ g' * r →
    (∀ κ ∈ 𝒞, aux_sym_7037.AuxNs207.auxDef_3393 g' κ) → wittMvpolyIdealDef_13 𝓜 I 𝒞 l D n k p₀ → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
      (a : InfinitePlace F → aux_sym_371 Φ B s) (b : FinitePlace F → aux_sym_371 Φ B s),
      numberFieldFinrankLogDef_10 (G g') F ≤ ρ * J → AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
      (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
      (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).aux_sym_8097 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).aux_sym_8097 𝓜 v u i) ≤ 1) →
      finrank ℚ F * J ≤ numberFieldPlaceLogDef_2 (fun κ : aux_sym_371 Φ B s => κ.aux_sym_5421 𝓜 l D v u) a b → mvpolyDef_257 e (r * J) t

def numberFieldMvpolyFinrankDef_95 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : AuxNs400 γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → mvpolyPolyIdealDef_4 𝓜 I → mvpolyPolyIdealDef_6 𝓜 I → AuxNs4843 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (g' : ℕ) (r : ℝ), g ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
    ∀ (F : Type) [Field F] [NumberField F]
      (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), numberFieldFinrankLogDef_10 (G g') F ≤ ρ * J →
      AuxNs1139 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
      aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 → (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
      ∀ a b, δ * finrank ℚ F * J ≤ aux_sym_5267 (fun β => (v (𝓜.aux_sym_4184 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
        mvpolyDef_257 e (r * J) t

def mvpolyIdealDef_8 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ))
  (M E : ℕ) τ ℬ (e B : ℕ) (δ C r ρ : ℝ), 0 < E → 𝒜.AuxNs454 I → aux_sym_280.mvpolyCoeffAevalDef_4 E τ → aux_sym_280.AuxNs311 𝒜 M τ ℬ →
    numberFieldPlaceMvpolyDef_31 ℬ I e B δ C r ρ → numberFieldPlaceMvpolyDef_31 𝒜 I e B δ C r ρ

def auxDef_3524 : Prop := numberFieldDef_42 → ∀ G G', aux_sym_7037.Lift G G' → auxDef_14062 G → numberFieldMvpolyRingHomDef G'
def AuxNs3437 : Prop := numberFieldTraceDef → numberFieldPlaceDef_8 → ∀ G G', aux_sym_7037.Lift G G' → numberFieldMatrixDetDef_12 G'
def auxDef_7171 : Prop := AuxNs210 → ∀ G G', aux_sym_7037.Lift G G' → mvpolyMatrixDetDef_20 G'
def auxDef_7936 : Prop := numberFieldDef_42 → numberFieldDef_156 → ∀ G G', aux_sym_7037.Lift G G' → numberFieldMvpolyRingHomDef G → mvpolyMatrixDetDef_20 G →
  numberFieldMatrixDetDef_12 G → aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_16 G'
def AuxNs917 : Prop := numberFieldDef_42 → ∀ G G', aux_sym_7037.Lift G G' → aux_sym_7037.AuxNs207.wittMvpolyPrimeDef_23 G →
  aux_sym_7037.AuxNs207.numberFieldMvpolyCoeffDef_5 G → numberFieldMvpolyRingHomDef_16 G → AuxNs976 G'
def AuxNs4001 : Prop := numberFieldPlaceFinrankDef_59 → numberFieldPlaceCardDef → numberFieldPlaceFinsetDef → ∀ G G', aux_sym_7037.Lift G G' → numberFieldPlaceFinrankDef_58 G'
def AuxNs3555 : Prop := numberFieldDef_42 → AuxNs866 → ∀ G G', aux_sym_7037.Lift G G' → AuxNs976 G → numberFieldPlaceFinrankDef_58 G →
  aux_sym_7037.AuxNs207.polyCardDef_2 G → aux_sym_7037.AuxNs207.wittMvpolyPolyDef_7 G → numberFieldSumDef_3 G → mvpolyPolyIdealDef_12 G' (· = 1)
def AuxNs4566 : Prop := numberFieldDef_42 → mvpolyIdealDef_8 → ∀ G G', aux_sym_7037.Lift G G' → aux_sym_7037.AuxNs207.mvpolyDef_20 G →
  aux_sym_7037.AuxNs207.mvpolyPolyCardDef_8 G → aux_sym_7037.AuxNs207.wittMvpolyPolyDef_6 G → mvpolyPolyIdealDef_12 G (· = 1) →
  mvpolyPolyIdealDef_12 G' fun _ => True
def AuxNs2647 : Prop := numberFieldDef_42 → ∀ G G', aux_sym_7037.Lift G G' → aux_sym_7037.AuxNs207.wittMvpolyIdealDef_5 G →
  aux_sym_7037.AuxNs207.wittPrimeCardDef_3 G → aux_sym_7037.AuxNs207.cardDef_6 G → (mvpolyPolyIdealDef_12 G fun _ => True) → numberFieldPlaceMvpolyDef_33 G'
def auxDef_9902 : Prop := numberFieldDef_42 → AuxNs6374 → ∀ G G', aux_sym_7037.Lift G G' → aux_sym_7037.AuxNs207.mvpolyIdealDef_46 G →
  numberFieldPlaceMvpolyDef_33 G → numberFieldMvpolyFinrankDef_95 G'

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
