module
public import Proofs.WittSubspace.CoreArithmeticNs1322SubmodulePrime6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceWeightNs10.Core

def IsWittTeichmullerPrimeEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  PolynomialRingsNs1582 n (D * wittTeichmullerCoeffDef_6 n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def IsWittPrimeCoeffLtPred2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (MatrixLinearNs166 K n ι)),
  (∀ j < n, D.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (wittTeichmullerCoeffDef_6 n D).coeff j ∈ IsSubmoduleAbsLePred p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-wittTeichmullerCoeffDef_6 n D).coeff j ∈ IsSubmoduleAbsLePred p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def MatrixLinearNs2308 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (wittDef_72 p K n (β := β) den).coeff j ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ IsSubmoduleAbsLePred p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def IsWittPrimeCoeffLtPred : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) (i : κ)
  (Z : WittVector p (MatrixLinearNs166 K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ submodulePrimeDef_6 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * IsSubmoduleAbsLePred p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def IsWittMvpolyPolyLePred56 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (sumDef_26 p K n den num (.inr l)).coeff j ∈
      submodulePrimeDef_6 p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def IsWittSubspaceEqPred1166 : Prop := IsWittPrimeCoeffLtPred2 → MatrixLinearNs2308 → IsWittPrimeCoeffLtPred → IsWittMvpolyPolyLePred56

def IsWittMvpolyPolyLtPred22 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : MatrixLinearNs166 K n (α ⊕ β)),
  0 < n → coeffDef_64 p K n (β := β) den ≠ 0 → A ∈ IsSubmoduleAbsLePred p _ K 1 b → IsMvpolyPolyNeZeroPred8 p K n den num A →
  ∑ I ∈ primeDef_20 p (fun _ : α ⊕ β => n) b, D p K I A * ((wittDef_72 p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - primeDef_202 p I)) * ev K _ (sumDef_26 p K n den num) (monomial I 1)) = 0

def IsWittSubspaceEqPred332 : Prop := IsWittTeichmullerPrimeEqPred → IsWittMvpolyPolyLtPred22

def IsWittMvpolyPolyEqPred12 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : MatrixLinearNs166 K n α) (A : MatrixLinearNs166 K n (α ⊕ β)),
  norm_le_of_sum_lem p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * norm_le_of_sum_lem p K n den num t A

def IsWittMvpolyPolyLtPred20 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  norm_le_of_sum_lem p K n den num t 1 = coeffDef_64 p K n (β := β) den ^ (n * t)

def IsWittMvpolyPolyLePred36 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : MatrixLinearNs166 K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ IsSubmoduleAbsLePred p _ K τ γ →
    norm_le_of_sum_lem p K n den num t A ∈ IsSubmoduleAbsLePred p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def IsWittSubspaceEqPred1240 : Prop := IsWittPrimeCoeffLtPred2 → MatrixLinearNs2308 → IsWittMvpolyPolyLePred36

def IsWittMvpolyPolyLePred28 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → coeffDef_64 p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : MatrixLinearNs166 K n (α ⊕ β)), t ≤ b → A ∈ IsSubmoduleAbsLePred p _ K 1 b → IsMvpolyPolyNeZeroPred8 p K n den num A →
    coeffDef_64 p K n (β := β) den ^ (n * (b - t)) * norm_le_of_sum_lem p K n den num t A ∈
      IsConvexMeasureLePred100 p K n t b (rel p K n den num) * IsSubmoduleAbsLePred p _ K 1 (b + n * c * b : ℕ)

def IsWittSubspaceEqPred804 : Prop := IsWittMvpolyPolyLtPred22 → IsWittMvpolyPolyLePred56 → MatrixLinearNs2308 → IsWittMvpolyPolyLePred28

end Arithmetic2.WittSubspaceWeightNs10.CoreArithmeticNs1322
