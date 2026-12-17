module
public import Proofs.WittVector.WittMvpolySubmodule61

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

def wittPrimeFinsetDef_7 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def aux_sym_8158 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : aux_sym_87 dep) : ℕ := Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) I

def auxDef_1441 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (aux_sym_87 dep) :=
  (aux_le_lem_6122 (p := p) (dep := dep) b).toFinset

def auxDef_12375 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (aux_sym_87 dep) :=
  (auxDef_1441 p dep t).filter fun I => aux_sym_377 p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def coeffOptionSumDef {ζ : Type} (k : ℕ) (R : AuxNs536 K n ζ) : AuxNs536 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aux_sym_3790 p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - aux_sym_8158 p a)) *
    ev K _ (fun w => aux_sym_3790 p (fun _ : Option ζ => n) K (some w) * wittPrimeFinsetDef_7 n (aux_sym_3790 p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def submoduleLinearMapDef_8 {ι : Type} (T : AuxNs536 K n ι →ₗ[K] AuxNs536 K n ι) (θ a : ℕ) (P : AuxNs536 K n ι) : Submodule K (AuxNs536 K n ι) :=
  Submodule.span K {x | ∃ I : aux_sym_87 fun _ : ι => n, aux_sym_377 p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure LinearMapStruct (T : AuxNs536 K n (α ⊕ β) →ₗ[K] AuxNs536 K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = aux_sym_5221 p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ submoduleDef_45 p _ K τ γ →
    T A ∈ submoduleDef_45 p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  aux_sym_8070 : ∀ (b : ℕ) A, θ ≤ b → A ∈ submoduleDef_45 p _ K 1 b → auxDef_2247 p K n den num A →
    aux_sym_5221 p K n (β := β) den ^ (n * (b - θ)) * T A ∈ aux_sym_8070 p K n θ b (rel p K n den num) * submoduleDef_45 p _ K 1 (b + n * c * b : ℕ)
end

def auxDef_1877 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def auxDef_8081 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def auxDef_6629 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def auxDef_11105 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def auxDef_10033 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def auxDef_7361 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def mvpolyPrimeSumDef_6 (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : AuxStruct4 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleDef_85 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ aux_sym_2528 p dep K h ∈ aux_sym_7393 p (2 * S) Q

end aux_sym_5167.aux_sym_10678.AuxNs2322
