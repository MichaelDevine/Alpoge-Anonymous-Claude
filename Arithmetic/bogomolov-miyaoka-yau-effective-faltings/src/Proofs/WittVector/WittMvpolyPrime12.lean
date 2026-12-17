module
public import Proofs.WittVector.WittMvpolySubmodule22

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.Core

def wittPrimeCoeffDef : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  AuxNs4661 n (D * wittPrimeFinsetDef_7 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def wittPrimeCoeffDef_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (AuxNs536 K n ι)),
  (∀ j < n, D.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittPrimeFinsetDef_7 n D).coeff j ∈ submoduleDef_45 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittPrimeFinsetDef_7 n D).coeff j ∈ submoduleDef_45 p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def AuxNs5583 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (wittDef_19 p K n (β := β) den).coeff j ∈ submoduleDef_45 p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ submoduleDef_45 p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def wittPrimeCoeffDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) (i : κ)
  (Z : WittVector p (AuxNs536 K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submoduleDef_112 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * submoduleDef_45 p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def wittMvpolyPrimeDef_56 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (auxDef_224 p K n den num (.inr l)).coeff j ∈
      submoduleDef_112 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * submoduleDef_45 p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def auxDef_10221 : Prop := wittPrimeCoeffDef_9 → AuxNs5583 → wittPrimeCoeffDef_3 → wittMvpolyPrimeDef_56

def wittMvpolyPrimeDef_50 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : AuxNs536 K n (α ⊕ β)),
  0 < n → aux_sym_5221 p K n (β := β) den ≠ 0 → A ∈ submoduleDef_45 p _ K 1 b → auxDef_2247 p K n den num A →
  ∑ I ∈ auxDef_1441 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_19 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - aux_sym_8158 p I)) * ev K _ (auxDef_224 p K n den num) (monomial I 1)) = 0

def auxDef_2854 : Prop := wittPrimeCoeffDef → wittMvpolyPrimeDef_50

def wittMvpolyPrimeDef_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : AuxNs536 K n α) (A : AuxNs536 K n (α ⊕ β)),
  aux_decl_93 p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * aux_decl_93 p K n den num t A

def wittMvpolyPrimeDef_46 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  aux_decl_93 p K n den num t 1 = aux_sym_5221 p K n (β := β) den ^ (n * t)

def auxDef_7689 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : AuxNs536 K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ submoduleDef_45 p _ K τ γ →
    aux_decl_93 p K n den num t A ∈ submoduleDef_45 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def auxDef_11064 : Prop := wittPrimeCoeffDef_9 → AuxNs5583 → auxDef_7689

def wittMvpolyPrimeDef_26 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → aux_sym_5221 p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : AuxNs536 K n (α ⊕ β)), t ≤ b → A ∈ submoduleDef_45 p _ K 1 b → auxDef_2247 p K n den num A →
    aux_sym_5221 p K n (β := β) den ^ (n * (b - t)) * aux_decl_93 p K n den num t A ∈
      aux_sym_8070 p K n t b (rel p K n den num) * submoduleDef_45 p _ K 1 (b + n * c * b : ℕ)

def auxDef_7030 : Prop := wittMvpolyPrimeDef_50 → wittMvpolyPrimeDef_56 → AuxNs5583 → wittMvpolyPrimeDef_26

end aux_sym_5167.aux_sym_10678.AuxNs2322
