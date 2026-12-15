module
public import Proofs.WittSubspace.CoreArithmeticNs1322WittTeichmullerCoeff
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

def PolynomialRingsNs182 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K) (F l)

def IsWittMvpolyPolyLePred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β))
  (k θ a : ℕ) (P : MatrixLinearNs166 K n (α ⊕ β)), WittSubspaceStruct196 p K n den num T k θ → P ∈ IsSubmoduleAbsLePred p _ K 1 k →
  (∀ k' : ℕ, wittSubspaceDef_560 n k θ a ≤ k' → IsWittMvpolyPolyExistsPred22 p K n T θ a P ≤ IsSubmoduleAbsLePred p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ IsSubmoduleAbsLePred p _ K τ γ →
    IsWittMvpolyPolyExistsPred22 p K n T θ a P ≤ IsSubmoduleAbsLePred p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def IsWittMvpolyPolyLePred18 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β)) (P R : MatrixLinearNs166 K n (α ⊕ β)) (u₀ : α),
  PolynomialRingsNs182 → PolynomialRingsNs54 → Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs12 → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → coeffDef_64 p K n (β := β) den ≠ 0 → WittSubspaceStruct196 p K n den num T k θ →
  P ∈ IsSubmoduleAbsLePred p _ K 1 k → R ∈ IsSubmoduleAbsLePred p _ K 1 k → IsMvpolyPolyNeZeroPred8 p K n den num (P - coeffDef_60 p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, wittSubspaceDef_614 n k θ a ≤ E → wittSubspaceDef_518 n k θ a + k * E ≤ k' →
  ∀ X ∈ IsWittMvpolyPolyExistsPred22 p K n T θ a P, ∃ B ∈ IsSubmoduleAbsLePred p _ K 1 k', coeffDef_60 p K n (β := β) u₀ ^ a * B ∈ IsSubmoduleAbsLePred p _ K 1 k' ∧
    coeffDef_64 p K n (β := β) den ^ E * (X - coeffDef_60 p K n (β := β) u₀ ^ a * B) ∈
      submoduleAbsDef_20 p K n k' (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 k'

def IsWittMvpolyPolyLePred50 : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β)) (P : MatrixLinearNs166 K n (α ⊕ β)) (Q : MatrixLinearNs166 K n σ) (γ : ℝ)
  (A : MatrixLinearNs166 K n α) (j : ℕ), PolynomialRingsNs182 → PolynomialRingsNs54 → Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs12 → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → coeffDef_64 p K n (β := β) den ≠ 0 →
  WittSubspaceStruct196 p K n den num T k θ → P ∈ IsSubmoduleAbsLePred p _ K 1 k → j ≤ k → Q ∈ submoduleAbsDef_16 p _ K 1 γ → γ ≤ k → A ∈ IsSubmoduleAbsLePred p _ K 1 k →
  IsMvpolyPolyNeZeroPred8 p K n den num (coeffDef_64 p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, wittSubspaceDef_828 n k θ a ≤ E → wittSubspaceDef_762 n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : CombinatoricsGraphNs4 fun _ : σ => n, deg_ne_lem p 1 I ≤ (θ : ℝ) - 1 →
    coeffDef_64 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (IsWittMvpolyPolyExistsPred22 p K n T θ a P ⊔ submoduleAbsDef_20 p K n k₂ (rel p K n den num)) * IsSubmoduleAbsLePred p _ K 1 k₁

def IsWittMvpolyPolyNeZeroPred2 : Prop := ∀ s n k θ a κ : ℕ, IsMvpolyPolyPrimeExistsPred70 (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (MatrixLinearNs166 K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : MatrixLinearNs166 K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → InjStruct36 p K n →
  Q ≠ 0 → Q ∈ submoduleAbsDef_16 p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : CombinatoricsGraphNs4 fun _ : σ => n, deg_ne_lem p 1 I ≤ (θ : ℝ) - 1 →
    coeffDef_64 p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * IsSubmoduleAbsLePred p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    coeffDef_64 p K n (β := β) den ^ E * IsPolynomialRingsExistsPred102 p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * IsSubmoduleAbsLePred p _ K 1 k₂

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
