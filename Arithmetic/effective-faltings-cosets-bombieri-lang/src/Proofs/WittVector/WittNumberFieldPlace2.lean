module
public import Proofs.WittVector.WittNumberFieldPlace8
public import Proofs.WittVector.WittMvpolySubmodule61
public import Proofs.NumberField.NumberFieldMvpolyFinrank62

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def AuxNs2862 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (AuxNs536 K n (α ⊕ β)), 𝒳 ≤ submoduleDef_45 p _ K 1 k ∧ 𝒳 ≤ submoduleDef_45 p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ submoduleDef_45 p (fun _ : α ⊕ β => n) K 1 k, aux_sym_5221 p K n den ^ E * (Q - coeffDef_24 p K n u ^ a * B) ∈
      aux_sym_8787 p K n k (rel p K n den num) * submoduleDef_45 p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      aux_sym_5221 p K n den ^ E * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ aux_sym_8787 p K n k (rel p K n den num)) * submoduleDef_45 p _ K 1 k

def AuxNs409 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → AuxNs536 K n (α ⊕ β)) (A : Fin m → AuxNs536 K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ submoduleDef_45 p _ K τ γ ∧ P i ∈ submoduleDef_45 p _ K 1 k ∧ R i ∈ submoduleDef_45 p _ K 1 k ∧ A i ∈ submoduleDef_45 p _ K 1 k ∧
      auxDef_2247 p K n den num (P i - coeffDef_24 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    auxDef_2247 p K n den num (aux_sym_5221 p K n den * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def wittMvpolyPrimeDef_38 : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → aux_sym_5221 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  AuxNs409 p K n den num e u τ γ κ k → AuxNs2862 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure AuxNs6790 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : aux_sym_7133 F ≤ ρ * J
  small : ∀ g, aux_sym_2211 (c g) ≤ ρ * J
  size : ∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k
  aux_sym_3930 : aux_sym_636 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, aux_sym_636 c (z ∘ .inl) den * z (.inr l) = aux_sym_636 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ aux_sym_17 M ≤ k * J

def AuxNs1135 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, aux_sym_2211 (H.coeff a) ≤ r) ∧ eval y H = 0

def AuxNs5867 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def wittNumberFieldMvpolyDef_19 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      AuxNs409 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def wittNumberFieldMvpolyDef_10 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    aux_sym_7133 F ≤ ρ * J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (u j, i))) ^ g j) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def auxDef_5819 : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (AuxNs536 K n ι)) (g : AuxNs536 K n ι) (h ℓ t w v : Fin d → AuxNs536 K n ι), g ∈ submoduleDef_45 p _ K 1 c →
  (∀ i, h i ∈ submoduleDef_45 p _ K 1 c ∧ ℓ i ∈ submoduleDef_45 p _ K 1 c ∧ t i ∈ submoduleDef_45 p _ K 1 c ∧ w i ∈ submoduleDef_45 p _ K 1 c ∧ v i ∈ submoduleDef_45 p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → AuxNs536 K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ submoduleDef_45 p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * submoduleDef_45 p _ K 1 k

def numberFieldMatrixDetDef_20 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, aux_sym_2211 (y i) ≤ Y) → L + Y + C * aux_sym_7133 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * aux_sym_7133 F ∧
      aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_2211 (v b i) ≤ 2 * Real.log w

def numberFieldMvpolyCoeffDef_6 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, aux_sym_2211 (c g) ≤ L) →
    (∀ a, aux_sym_2211 ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, aux_sym_2211 (x l) ≤ L) → aux_sym_2211 (aux_sym_636 c x f) ≤ N * L

def AuxNs770 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * aux_sym_7133 F

def numberFieldFinrankDef_29 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ aux_sym_2211 y ≤ aux_sym_17 m + C * aux_sym_7133 F

def auxDef_6669 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ aux_sym_2211 (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def numberFieldPlaceDef_4 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ aux_sym_7133 F ∧ ∀ x y : 𝓞 F,
  aux_sym_2211 (x * y) ≤ aux_sym_2211 x + aux_sym_2211 y ∧ aux_sym_2211 (x + y) ≤ max (aux_sym_2211 x) (aux_sym_2211 y) + 1 ∧ aux_sym_2211 (-x) = aux_sym_2211 x ∧ 0 ≤ aux_sym_2211 x ∧
  (y ≠ 0 → aux_sym_2211 x ≤ aux_sym_2211 (x * y) + ((finrank ℚ F : ℝ) - 1) * aux_sym_2211 y) ∧ ht (x : F) ≤ aux_sym_2211 x ∧
  aux_sym_17 (Algebra.norm ℤ x) ≤ finrank ℚ F * aux_sym_2211 x ∧
  (x ≠ 0 → aux_sym_17 (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (aux_sym_2211 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, aux_sym_2211 (n : 𝓞 F) = aux_sym_17 n

def numberFieldPlaceIdealDef_8 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (aux_sym_7133 F) * t w

abbrev auxDef_117 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def mvpolyDef_41 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (auxDef_117 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def AuxNs5276 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : auxDef_117 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, AuxNs2862 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : aux_sym_3628 p (auxDef_117 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := auxDef_117 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : auxDef_117 α β μ × Fin d => n) K (l, q.2))
          (mvpolyDef_41 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, aux_sym_2528 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def AuxNs278 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), aux_sym_7133 F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ aux_sym_2211 (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ aux_sym_2211 (w f s i) ≤ ν) ∧
      (∀ f, aux_sym_2211 (y f) ≤ ν' ∧ aux_sym_2211 (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ aux_sym_2211 U ≤ N * J ∧ M ≠ 0 ∧
      aux_sym_2211 M ≤ N * aux_sym_7133 F ∧ aux_sym_2211 μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + numberFieldPlaceLogDef_2 β a b ≤ aux_sym_17 (Algebra.norm ℤ U) + N * aux_sym_7133 F

abbrev aux_sym_311 (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev auxDef_230 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def aux_sym_311.aux_decl_360 {ι φ : Type} (f : φ) (s : Bool) : aux_sym_311 ι φ := .inr (.inl (f, if s then 1 else 0))
def aux_sym_311.aux_sym_167 {σ ν φ : Type} (o : Option σ) : aux_sym_311 (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def auxDef_8776 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : aux_sym_311 ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (aux_sym_311.aux_decl_360 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def AuxNs5676 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : aux_sym_280 γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ)
    (num : auxDef_230 ζ φ → MvPolynomial (Option γ ⊕ aux_sym_311 ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : aux_sym_311 ι φ → R),
    (IsUnit (aux_sym_636 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → mvpolyPolyEvalDef_14 c t Θ 𝒜.W = 0 →
      let D := aux_sym_636 c t 𝒜.D
      let β := fun f => mvpolyPolyEvalDef_14 c t Θ (𝒜.β f)
      (IsUnit (aux_sym_636 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (aux_sym_311.aux_decl_360 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (auxDef_8776 A x D β 2 true)) ∧
      aux_sym_636 c' x den * x (.inl none) ^ e * ∏ f, β f =
        aux_sym_636 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * auxDef_8776 A x D β 2 true ∧
      (IsUnit (aux_sym_636 c' x den) → ∀ w : auxDef_230 ζ φ → R, (∀ l, aux_sym_636 c' x den * w l = aux_sym_636 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (aux_sym_311.aux_decl_360 f s) * mvpolyPolyEvalDef_14 c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * auxDef_8776 A x D β 2 true =
          x (.inr (.inr 0)) * (auxDef_8776 A x D β 3 false + w none * auxDef_8776 A x D β 2 true))

def polyDef_50 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : aux_sym_280 γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, AuxNs5676 𝒜 A e den cof num

def AuxNs6365 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : aux_sym_280 γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → AuxNs5676 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (aux_sym_1256.aux_sym_7932 p))
    (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → AuxNs536 (aux_sym_1256.aux_sym_7932 p) n σ) (R : Fin m → φ → AuxNs536 (aux_sym_1256.aux_sym_7932 p) n ζ)
      (h : MvPolynomial σ (aux_sym_1256.aux_sym_7932 p)), h ≠ 0 → h.totalDegree ≤ e → aux_sym_2528 p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ submoduleDef_45 p _ _ 1 k ∧ ∀ f, R i f ∈ submoduleDef_45 p _ _ 1 k ∧ 𝒜.AuxNs781 p n c f (Q i) (R i f)) →
    ∀ (τ : aux_sym_311 (σ ⊕ ν) φ ⊕ auxDef_230 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (aux_sym_311.aux_decl_360 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', AuxNs409 p _ n (specialize c' den) (fun l => specialize c' (num l)) aux_sym_311.aux_sym_167 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def auxDef_584 : Prop := numberFieldPlaceDef_4 → auxDef_13219 → wittNumberFieldMvpolyDef_10
def auxDef_3676 : Prop := AuxNs210 → auxDef_5819 → AuxNs5276
def auxDef_9093 : Prop :=
  numberFieldPlaceDef_4 → wittNumberFieldMvpolyDef_10 → AuxNs5276 → numberFieldMatrixDetDef_20 → numberFieldMvpolyCoeffDef_6 → AuxNs770 → AuxNs5867
def auxDef_4107 : Prop := AuxNs210 → wittMvpolyPrimeDef_38
def auxDef_3820 : Prop := numberFieldPlaceDef_4 → wittMvpolyPrimeDef_38 → numberFieldMvpolyCoeffDef_6 → AuxNs5867 → wittNumberFieldMvpolyDef_19
def auxDef_11852 : Prop := numberFieldPlaceDef_4 → AuxNs770 → numberFieldFinrankDef_29 → auxDef_6669 → AuxNs278
def auxDef_8049 : Prop := AuxNs210 → numberFieldMvpolyCoeffDef_6 → AuxNs6365
def auxDef_7236 : Prop := numberFieldPlaceDef_4 → wittNumberFieldMvpolyDef_19 → AuxNs278 → polyDef_50 → AuxNs6365 → auxDef_6669 →
  numberFieldMvpolyCoeffDef_6 → auxDef_239 (· = 1)
def auxDef_2361 : Prop := numberFieldPlaceDef_4 → (numberFieldPlaceIdealDef_8 → AuxNs770) ∧ numberFieldMvpolyCoeffDef_6 ∧ auxDef_6669
def auxDef_7418 : Prop := numberFieldPlaceDef_4 → aux_sym_10678.Core.matrixDetCardDef → numberFieldFinrankDef_29 ∧ numberFieldMatrixDetDef_20

theorem aux_lem_6599 (aux_sym_6476 : AuxNs210) (main : auxDef_4107) (lattice : aux_sym_10678.Core.matrixDetCardDef) (aux_sym_8186 : numberFieldPlaceDef_4)
    (h_step_12674 : numberFieldPlaceIdealDef_8) (integers : auxDef_2361) (aux_sym_2240 : auxDef_7418) (wide : auxDef_584)
    (aux_sym_7831 : auxDef_5819) (algebra : auxDef_3676) (aux_sym_7389 : auxDef_9093) (aux_sym_8214 : auxDef_3820) (merge : auxDef_11852)
    (aux_sym_2690 : polyDef_50) (input : auxDef_8049) (aux_sym_1628 : auxDef_7236) : auxDef_13418 := fun aux_sym_2185 =>
  let ⟨aux_sym_4647, bound, denominator⟩ := integers aux_sym_8186
  let ⟨residue, short⟩ := aux_sym_2240 aux_sym_8186 lattice
  aux_sym_1628 aux_sym_8186 (aux_sym_8214 aux_sym_8186 (main aux_sym_6476) bound
      (aux_sym_7389 aux_sym_8186 (wide aux_sym_8186 aux_sym_2185) (algebra aux_sym_6476 aux_sym_7831) short bound (aux_sym_4647 h_step_12674)))
    (merge aux_sym_8186 (aux_sym_4647 h_step_12674) residue denominator) aux_sym_2690 (input aux_sym_6476 bound) denominator bound

end aux_sym_5167.V.aux_sym_309
