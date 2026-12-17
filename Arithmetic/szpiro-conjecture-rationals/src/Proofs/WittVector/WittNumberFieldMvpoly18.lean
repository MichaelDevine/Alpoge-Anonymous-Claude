module
public import Proofs.WittVector.WittNumberFieldMvpoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_4157 aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open aux_sym_5167.V (aux_sym_636)

def mvpolyRingHomEvalDef : Prop := ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (x : α → R)
  (g : MvPolynomial (γ ⊕ α) ℤ), eval (f ∘ x) (specialize (f ∘ c) g) = f (aux_sym_636 c x g)

def AuxNs1683 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (x : α → WittVector p K), 0 < n → (eval x den).coeff 0 ≠ 0 →
    aux_sym_5221 p K n (β := β) den ≠ 0

def wittNumberFieldMvpolyDef_14 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (γ α β σ μ : Type) [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (mon : μ → σ →₀ ℕ) (τ : auxDef_117 α β μ → ℝ)
    (γ' t s : ℝ) (h_step_7962 : ℕ → ℝ) (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (x : auxDef_117 α β μ → 𝓞 F)
    (p : ℕ) [Fact p.Prime] (ϕ : Fin d → (𝓞 F →+* WittVector p (aux_sym_1256.aux_sym_7932 p))),
    (∀ y, ∏ i, ϕ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (aux_sym_1256.aux_sym_7932 p))) →
    (∀ i, (specialize (ϕ i ∘ c) den).totalDegree ≤ N) → Function.Injective mon →
    (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, AuxNs2862 p (aux_sym_1256.aux_sym_7932 p) n (specialize (ϕ i ∘ c) den) (fun l => specialize (ϕ i ∘ c) (num l)) e u
      (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ h_step_7962 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤
      h_step_7962 (j + 1)) →
    (∀ Q ∈ null (ι := auxDef_117 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p (aux_sym_1256.aux_sym_7932 p) n k'
        (fun q => eval₂ ((WittVector.map C).comp (ϕ q.2))
          (fun l => aux_sym_3790 p (fun _ : auxDef_117 α β μ × Fin d => n) (aux_sym_1256.aux_sym_7932 p) (l, q.2))
          (mvpolyDef_41 (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1))
        (fun q => τ q.1) h_step_7962
        (fun j _ => (∏ i, aux_sym_2528 p _ (aux_sym_1256.aux_sym_7932 p) (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^
          (if j = 0 then 1 else G (j - 1))) (d + 1),
      ev (aux_sym_1256.aux_sym_7932 p) _ (fun q => ϕ q.2 (x q.1)) Q = 0) →
    (p : ℤ) ∣ Algebra.norm ℤ (x (.inr (.inl 1)) * aux_sym_636 c (fun l => x (.inl (.inl l))) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det)

def auxDef_11368 : Prop :=
  AuxNs5276 → wittNumberFieldRingHomDef → mvpolyRingHomDef_7 → mvpolyRingHomEvalDef → wittNumberFieldMvpolyDef_14

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
