module
public import Proofs.WittVector.WittNumberFieldPlace5
public import Proofs.MvPolynomial.MvpolyRingHomAevalEq2
public import Proofs.NumberField.NumberFieldPlaceFinrankNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_309.AuxNs5257
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

abbrev auxDef_11557 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (auxDef_11557 σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (auxDef_11557 σ κ) := Fintype.ofFinite _

def numberFieldMvpolyCoeffDef_2 (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (N : ℕ) : Prop :=
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, aux_sym_2211 (c g) ≤ L) →
    (∀ a, aux_sym_2211 ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, aux_sym_2211 (x l) ≤ L) → aux_sym_2211 (aux_sym_636 c x f) ≤ N * L

def numberFieldMatrixDetDef_16 (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ] (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, aux_sym_2211 (y i) ≤ Y) → L + Y + C * aux_sym_7133 F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * aux_sym_7133 F ∧
      aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_2211 (v b i) ≤ 2 * Real.log w

def wittMvpolyMatrixDef_11 (d N n k a a' κ E c₀ : ℕ) (Γ : ℕ → ℕ) (k₀ : ℕ) : Prop :=
  ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : auxDef_117 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, AuxNs2862 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : aux_sym_3628 p (auxDef_117 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := auxDef_117 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : auxDef_117 α β μ × Fin d => n) K (l, q.2))
          (mvpolyDef_41 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, aux_sym_2528 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def wittNumberFieldMvpolyDef_17 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    aux_sym_7133 F ≤ ρ * J → (∀ l, aux_sym_2211 (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, aux_sym_2211 ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → aux_sym_17 M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aux_sym_3790 p (fun _ : ι × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, aux_sym_2528 p _ _ (X (u j, i))) ^ g j) s,
        ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def wittNumberFieldMvpolyDef_2 {γ α β σ : Type} [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r ρ : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    AuxNs6790 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * aux_sym_17 (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p),
      aux_sym_5221 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      AuxNs2862 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    AuxNs1135 κ (r * J) fun i => z (.inl (e i))

def mvpolyFinsetCardDef_10 : Prop := numberFieldPlaceDef_4 → AuxNs770 →
  ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ) (r : ℝ), 0 < n → 0 < r →
  ∀ (N₀ c₀ k₀ k' : ℕ) (C ρ' ρ : ℝ) (h_step_54453 : β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ → ℕ) (Γ : ℕ → ℕ),
    numberFieldMvpolyCoeffDef_2 γ α den N₀ →
    (∀ q, numberFieldMvpolyCoeffDef_2 γ (auxDef_117 α β (auxDef_11557 σ κ)) (mvpolyDef_288 den num e u a E Subtype.val q) (h_step_54453 q)) →
    numberFieldMatrixDetDef_16 d (auxDef_11557 σ κ) C →
    wittMvpolyMatrixDef_11 d N₀ n k a a' κ E c₀ Γ k₀ →
    (let W₀ : ℝ := r + κ * k + |C| + 1
     let aux_sym_4373 : ℝ := N₀ * (k + 1) + 2 * d
     let T : ℝ := k + a * k + (d + 1 + E) * aux_sym_4373 + 2 * W₀
     let K₁ : ℝ := k + d * (2 * aux_sym_4373 + W₀ + card (auxDef_11557 σ κ) * W₀ + (card (auxDef_11557 σ κ)).factorial)
     (∀ j, c₀ * T + 1 + a' * W₀ + d * a' * W₀ + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
     k₀ + k + 2 + ⌈T⌉₊ + ∑ j ∈ Finset.range d, Γ j + ∑ q, h_step_54453 q + ⌈K₁⌉₊ ≤ k') →
    0 < ρ' → wittNumberFieldMvpolyDef_17 d (auxDef_117 α β (auxDef_11557 σ κ))
      (β ⊕ Bool ⊕ auxDef_11557 σ κ × auxDef_11557 σ κ) n (d + 1) k' ρ' →
    0 < ρ → ρ ≤ 1 → ρ ≤ r / (4 * (|C| + 1)) → ρ ≤ 1 / (8 * E * d ^ 2 + 1) → ρ ≤ ρ' / (∑ q, h_step_54453 q + 1) →
    wittNumberFieldMvpolyDef_2 den num e u n k d a a' κ E r ρ

def mvpolyDef_133 : Prop :=
  ∀ (γ α β σ : Type) (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α)
    (a E κ g : ℕ), aux_sym_388 g den → (∀ l, aux_sym_388 g (num l)) → a + E + κ ≤ g →
    ∀ q, aux_sym_388 (g + 2) (mvpolyDef_288 den num e u a E (Subtype.val : auxDef_11557 σ κ → σ →₀ ℕ) q)

def cardDef_26 : Prop :=
  ∀ (σ : Type) [Fintype σ] (κ : ℕ), card (auxDef_11557 σ κ) ≤ (κ + 1) ^ card σ

def finsetSumDef_12 : Prop :=
  ∀ (A W r : ℝ) (d b : ℕ), 0 ≤ A → 0 ≤ W → 0 < r → A ≤ b → W ≤ b → d ≤ b → 1 ≤ b * r →
    ∃ Γ : ℕ → ℕ, (∀ j, A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j) ∧
      ∀ j, Γ j ≤ (6 * b ^ 3 + 2) ^ (j + 1)

def AuxNs1046 : Prop := mvpolyFinsetCardDef_10 → mvpolyDef_133 → cardDef_26 → finsetSumDef_12 →
  aux_sym_5167.V.aux_sym_7037.AuxNs207.auxDef_7936

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs207
