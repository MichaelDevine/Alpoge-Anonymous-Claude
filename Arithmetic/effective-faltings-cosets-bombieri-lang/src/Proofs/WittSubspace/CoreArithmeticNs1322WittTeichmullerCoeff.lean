module
public import Proofs.WittSubspace.WittSubspaceNs42MatrixLinearNs166

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

def wittTeichmullerCoeffDef_6 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def primeDef_202 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : CombinatoricsGraphNs4 dep) : ℕ := Finsupp.weight (fun v : ConvexMeasureNs106 dep => p ^ v.1.2) I

def primeDef_20 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (CombinatoricsGraphNs4 dep) :=
  (abs_le_lem_1396 (p := p) (dep := dep) b).toFinset

def IsPrimePrimeLtPred6 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (CombinatoricsGraphNs4 dep) :=
  (primeDef_20 p dep t).filter fun I => deg_ne_lem p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def primeSuppCoeffDef {ζ : Type} (k : ℕ) (R : MatrixLinearNs166 K n ζ) : MatrixLinearNs166 K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - primeDef_202 p a)) *
    ev K _ (fun w => threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K (some w) * wittTeichmullerCoeffDef_6 n (threeSiteGhzOrWittVar p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def IsWittMvpolyPolyExistsPred22 {ι : Type} (T : MatrixLinearNs166 K n ι →ₗ[K] MatrixLinearNs166 K n ι) (θ a : ℕ) (P : MatrixLinearNs166 K n ι) : Submodule K (MatrixLinearNs166 K n ι) :=
  Submodule.span K {x | ∃ I : CombinatoricsGraphNs4 fun _ : ι => n, deg_ne_lem p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure WittSubspaceStruct196 (T : MatrixLinearNs166 K n (α ⊕ β) →ₗ[K] MatrixLinearNs166 K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = coeffDef_64 p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ IsSubmoduleAbsLePred p _ K τ γ →
    T A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  IsConvexMeasureLePred100 : ∀ (b : ℕ) A, θ ≤ b → A ∈ IsSubmoduleAbsLePred p _ K 1 b → IsMvpolyPolyNeZeroPred8 p K n den num A →
    coeffDef_64 p K n (β := β) den ^ (n * (b - θ)) * T A ∈ IsConvexMeasureLePred100 p K n θ b (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 (b + n * c * b : ℕ)
end

def wittSubspaceDef_182 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def wittSubspaceDef_614 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def wittSubspaceDef_518 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def wittSubspaceDef_828 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def wittSubspaceDef_762 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def wittSubspaceDef_560 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def IsMvpolyPolyPrimeExistsPred70 (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : CoreArithmeticNs16 K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ submoduleAbsDef_16 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ IsPolynomialRingsExistsPred102 p dep K h ∈ IsIdealSuppAbsExistsPred p (2 * S) Q

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
