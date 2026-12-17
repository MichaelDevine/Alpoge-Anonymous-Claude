module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ μ : Type} {d : ℕ}

def wittMvpolyEvalDef_2 (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) :
    aux_sym_3628 p ((β ⊕ Bool ⊕ μ × μ) × Fin d) (AuxNs536 K n (auxDef_117 α β μ × Fin d)) := fun q =>
  eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : auxDef_117 α β μ × Fin d => n) K (l, q.2))
    (mvpolyDef_41 (den q.2) (num q.2) e u a E mon q.1)

def aux_sym_195 (G : ℕ → ℕ) : ℕ → Unit → AuxNs536 K n (auxDef_117 α β μ × Fin d) := fun j _ =>
  (∏ i, aux_sym_2528 p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1))

def aux_sym_8607 (k' : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K))
    (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (τ : auxDef_117 α β μ → ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ) (j : ℕ) :
    Submodule K (AuxNs536 K n (auxDef_117 α β μ × Fin d)) :=
  null (ι := auxDef_117 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
    (wittMvpolyEvalDef_2 p K n den num e u a E mon) (fun q => τ q.1) γ (aux_sym_195 p K n G) j

def auxDef_7583 (j : Fin 4) (i : Fin d) : AuxNs536 K n (auxDef_117 α β μ × Fin d) :=
  aux_sym_2528 p _ K (X ((.inr (.inl j) : auxDef_117 α β μ), i))

def wittMvpolyCoeffDef_4 (den : Fin d → MvPolynomial α (WittVector p K)) (i : Fin d) : AuxNs536 K n (auxDef_117 α β μ × Fin d) :=
  (eval₂ (WittVector.map C) (fun l => aux_sym_3790 p (fun _ : auxDef_117 α β μ × Fin d => n) K ((.inl (.inl l) : auxDef_117 α β μ), i))
    (den i)).coeff 0 ^ p ^ (n - 1)

def mvpolyDef_312 (e : σ → α) (h : MvPolynomial σ K) (i : Fin d) : AuxNs536 K n (auxDef_117 α β μ × Fin d) :=
  aux_sym_2528 p _ K (rename (fun s => ((.inl (.inl (e s)) : auxDef_117 α β μ), i)) h)

def wittMvpolyProdDef (den : Fin d → MvPolynomial α (WittVector p K)) (E : ℕ) : AuxNs536 K n (auxDef_117 α β μ × Fin d) :=
  ∏ i, (auxDef_7583 (β := β) (μ := μ) p K n 1 i * wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K n den i) ^ E

def mvpolyCoeffSumDef_16 [Fintype μ] (mon : μ → σ →₀ ℕ) (h : MvPolynomial σ K) (b : μ) (i : Fin d) :
    AuxNs536 K n (auxDef_117 α β μ × Fin d) :=
  ∑ j, h.coeff (mon j) • aux_sym_2528 p _ K (X ((.inr (.inr (.inr (b, j, true))) : auxDef_117 α β μ), i))

def wittMvpolyFinsetDef_2 [Fintype μ] (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K)
    (a' E : ℕ) (G : ℕ → ℕ) (b : Fin d → μ) : AuxNs536 K n (auxDef_117 α β μ × Fin d) :=
  wittMvpolyProdDef (β := β) (μ := μ) p K n den E * ∏ i : Fin d, (mvpolyCoeffSumDef_16 (β := β) p K n mon (h i) (b i) i ^ (a' + G i) *
    ∏ i' ∈ Finset.univ.erase i, auxDef_7583 (β := β) (μ := μ) p K n 3 i' ^ G i)
end

def primeCoeffDef_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n k : ℕ) {ι κ : Type}
  (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (q : κ), 0 < n → 1 ≤ k → (r q).coeff 0 ^ p ^ (n - 1) ∈ aux_sym_8787 p K n k r

def AuxNs3903 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β]
  [Fintype μ] (n d k a E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K))
  (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ), 0 < n → 1 ≤ k →
  ∀ i : Fin d,
    auxDef_7583 (β := β) (μ := μ) p K n 1 i - auxDef_7583 (β := β) (μ := μ) p K n 0 i * wittMvpolyCoeffDef_4 (β := β) (μ := μ) p K n den i ∈
        aux_sym_8787 p K n k (wittMvpolyEvalDef_2 p K n den num e u a E mon) ∧
    auxDef_7583 (β := β) (μ := μ) p K n 2 i -
        aux_sym_2528 p _ K (X ((.inl (.inl u) : auxDef_117 α β μ), i)) ^ a * auxDef_7583 (β := β) (μ := μ) p K n 1 i ^ E ∈
        aux_sym_8787 p K n k (wittMvpolyEvalDef_2 p K n den num e u a E mon) ∧
    (∀ b j, aux_sym_2528 p _ K (X ((.inr (.inr (.inr (b, j, true))) : auxDef_117 α β μ), i)) -
        (aux_sym_2528 p _ K (X ((.inr (.inr (.inl b)) : auxDef_117 α β μ), i)) *
            mvpolyDef_312 (β := β) (μ := μ) p K n e (monomial (mon j) 1) i +
          auxDef_7583 (β := β) (μ := μ) p K n 3 i * aux_sym_2528 p _ K (X ((.inr (.inr (.inr (b, j, false))) : auxDef_117 α β μ), i))) ∈
        aux_sym_8787 p K n k (wittMvpolyEvalDef_2 p K n den num e u a E mon)) ∧
    ∀ k₀ ≤ k, (aux_sym_8787 p K n k₀ (rel p K n (den i) (num i))).map
        (pull p K n (fun l : α ⊕ β => ((.inl l : auxDef_117 α β μ), i))).toLinearMap ≤
      aux_sym_8787 p K n k (wittMvpolyEvalDef_2 p K n den num e u a E mon)

def AuxNs3023 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₁ : ℕ, ∀ k' ≥ c₁,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : auxDef_117 α β μ → ℝ) (γ' t : ℝ) (γ : ℕ → ℝ) (G : ℕ → ℕ),
    (∀ i, (den i).totalDegree ≤ N) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) →
    (∀ i, AuxNs2862 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    ∃ h : Fin d → MvPolynomial σ K, (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) ∧
      wittMvpolyProdDef (β := β) (μ := μ) p K n den E * ∏ i, mvpolyDef_312 (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
        (aux_sym_8607 p K n k' den num e u a E mon τ γ G 1 ⊔ aux_sym_8787 p K n k' (wittMvpolyEvalDef_2 p K n den num e u a E mon)) *
          submoduleDef_45 p _ K 1 c₁

def AuxNs2960 : Prop := ∀ (d N n a' κ E c₁ : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (a : ℕ) (mon : μ → σ →₀ ℕ) (h : Fin d → MvPolynomial σ K) (τ : auxDef_117 α β μ → ℝ) (t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ i, (h i).IsHomogeneous κ) → (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    wittMvpolyProdDef (β := β) (μ := μ) p K n den E * ∏ i, mvpolyDef_312 (β := β) (μ := μ) p K n e (h i) i ^ a' ∈
      (aux_sym_8607 p K n k' den num e u a E mon τ γ G 1 ⊔ aux_sym_8787 p K n k' (wittMvpolyEvalDef_2 p K n den num e u a E mon)) *
        submoduleDef_45 p _ K 1 c₁ →
    ∀ b : Fin d → μ, wittMvpolyFinsetDef_2 (β := β) p K n den mon h a' E G b ∈ aux_sym_8607 p K n k' den num e u a E mon τ γ G (d + 1)

def AuxNs4936 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype μ]
  [DecidableEq μ] (n d κ a' E : ℕ) (den : Fin d → MvPolynomial α (WittVector p K)) (mon : μ → σ →₀ ℕ)
  (h : Fin d → MvPolynomial σ K) (G : ℕ → ℕ) (x : aux_sym_3628 p (auxDef_117 α β μ × Fin d) K), 0 < n →
  Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) → (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous κ) →
  (∀ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
    (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 ≠ 0) →
  ∃ b : Fin d → μ, ev K _ x (wittMvpolyFinsetDef_2 (β := β) p K n den mon h a' E G b) ≠ 0

def auxDef_784 : Prop := AuxNs210 → primeCoeffDef_9 → AuxNs3903
def auxDef_9278 : Prop := AuxNs210 → AuxNs3903 → AuxNs3023
def auxDef_4303 : Prop := auxDef_5819 → AuxNs3903 → AuxNs2960

theorem aux_lem_25701 (h_step_39391 : primeCoeffDef_9) (aux_sym_6286 : auxDef_784) (one : auxDef_9278)
    (descend : auxDef_4303) (last : AuxNs4936) : auxDef_3676 := by
  intro aux_sym_6476 aux_sym_7831 d N n k a a' κ E hn
  have hb := aux_sym_6286 aux_sym_6476 h_step_39391
  obtain ⟨c₁, hc₁⟩ := one aux_sym_6476 hb d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := descend aux_sym_7831 hb d N n a' κ E c₁ hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨max k₀ c₁, fun k' hk' p _ K α β σ μ _ _ _ _ _ _ den num e u mon τ γ' t s γ hden h_step_16576 hsurj hτ hs h_step_12634 h_step_29846
    hγ x hx => ?_⟩
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  obtain ⟨h, hh, hstart⟩ :=
    hc₁ k' (le_of_max_le_right hk') p K α β σ μ den num e u mon τ γ' t γ G hden hτ h_step_12634 h_step_29846
  obtain ⟨b, hb'⟩ := last p K α β σ μ n d κ a' E den mon h G x hn h_step_16576 hsurj hh aux_sym_8036
  exact hb' (hx _ (hk₀ k' (le_of_max_le_left hk') p K α β σ μ den num e u a mon h τ t s γ hden h_step_16576 hsurj
    (fun i => (hh i).2) hτ hs hγ hstart b))

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5276
