module
public import Proofs.WittVector.WittMvpolySubmodule21
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

def AuxNs649 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α ⊕ β => n) K) (F l)

def wittMvpolyLinearMapDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : AuxNs536 K n (α ⊕ β) →ₗ[K] AuxNs536 K n (α ⊕ β))
  (k θ a : ℕ) (P : AuxNs536 K n (α ⊕ β)), LinearMapStruct p K n den num T k θ → P ∈ submoduleDef_45 p _ K 1 k →
  (∀ k' : ℕ, auxDef_7361 n k θ a ≤ k' → submoduleLinearMapDef_8 p K n T θ a P ≤ submoduleDef_45 p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ submoduleDef_45 p _ K τ γ →
    submoduleLinearMapDef_8 p K n T θ a P ≤ submoduleDef_45 p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def wittMvpolyLinearMapDef_3 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : AuxNs536 K n (α ⊕ β) →ₗ[K] AuxNs536 K n (α ⊕ β)) (P R : AuxNs536 K n (α ⊕ β)) (u₀ : α),
  AuxNs649 → AuxNs210 → aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs69 → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → aux_sym_5221 p K n (β := β) den ≠ 0 → LinearMapStruct p K n den num T k θ →
  P ∈ submoduleDef_45 p _ K 1 k → R ∈ submoduleDef_45 p _ K 1 k → auxDef_2247 p K n den num (P - coeffDef_24 p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, auxDef_8081 n k θ a ≤ E → auxDef_6629 n k θ a + k * E ≤ k' →
  ∀ X ∈ submoduleLinearMapDef_8 p K n T θ a P, ∃ B ∈ submoduleDef_45 p _ K 1 k', coeffDef_24 p K n (β := β) u₀ ^ a * B ∈ submoduleDef_45 p _ K 1 k' ∧
    aux_sym_5221 p K n (β := β) den ^ E * (X - coeffDef_24 p K n (β := β) u₀ ^ a * B) ∈
      aux_sym_8787 p K n k' (rel p K n den num) * submoduleDef_45 p _ K 1 k'

def wittMvpolyLinearMapDef_5 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : AuxNs536 K n (α ⊕ β) →ₗ[K] AuxNs536 K n (α ⊕ β)) (P : AuxNs536 K n (α ⊕ β)) (Q : AuxNs536 K n σ) (γ : ℝ)
  (A : AuxNs536 K n α) (j : ℕ), AuxNs649 → AuxNs210 → aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs69 → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → aux_sym_5221 p K n (β := β) den ≠ 0 →
  LinearMapStruct p K n den num T k θ → P ∈ submoduleDef_45 p _ K 1 k → j ≤ k → Q ∈ submoduleDef_85 p _ K 1 γ → γ ≤ k → A ∈ submoduleDef_45 p _ K 1 k →
  auxDef_2247 p K n den num (aux_sym_5221 p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, auxDef_11105 n k θ a ≤ E → auxDef_10033 n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : aux_sym_87 fun _ : σ => n, aux_sym_377 p 1 I ≤ (θ : ℝ) - 1 →
    aux_sym_5221 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (submoduleLinearMapDef_8 p K n T θ a P ⊔ aux_sym_8787 p K n k₂ (rel p K n den num)) * submoduleDef_45 p _ K 1 k₁

def wittMvpolySubmoduleDef_15 : Prop := ∀ s n k θ a κ : ℕ, mvpolyPrimeSumDef_6 (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (AuxNs536 K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : AuxNs536 K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → wittDef_12 p K n →
  Q ≠ 0 → Q ∈ submoduleDef_85 p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : aux_sym_87 fun _ : σ => n, aux_sym_377 p 1 I ≤ (θ : ℝ) - 1 →
    aux_sym_5221 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * submoduleDef_45 p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    aux_sym_5221 p K n (β := β) den ^ E * aux_sym_2528 p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * submoduleDef_45 p _ K 1 k₂

end aux_sym_5167.aux_sym_10678.AuxNs2322
