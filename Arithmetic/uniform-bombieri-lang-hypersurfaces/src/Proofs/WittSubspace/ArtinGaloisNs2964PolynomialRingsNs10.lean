import Proofs.WittSubspace.TensorLiouvilleNs102CoreArithmeticNs12
set_option autoImplicit false

namespace ArtinGaloisNs2964
open PolynomialRingsNs

def PolynomialRingsNs10 (σ : ℕ) (a : ArtinGaloisStruct462) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure Data2 (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ι → ℕ
  f : ∀ i, PolynomialRingsNs582 1 (d i)
  x : ι → Fin 2 → ArtinGaloisStruct462
  W : Set (MvPolynomial (ι × Fin 2) ArtinGaloisStruct462)
  card : Fintype.card ι ≤ σ
  deg : ∀ i, 2 ≤ d i ∧ d i ≤ σ
  map : ∀ i j m, PolynomialRingsNs10 σ (((f i).F j).coeff m)
  point : ∀ i, x i ≠ 0 ∧ ∀ j, PolynomialRingsNs10 σ (x i j)
  forms : ∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, PolynomialRingsNs10 σ (A.coeff m)

def Data2.IsMvpolyPolyAbsEqZeroPred8 {σ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (D : Data2 σ ι) : Set (ι → ℕ) :=
  {n | ∀ A ∈ D.W, MvPolynomial.eval (fun p => (D.f p.1).zmodZmodDef_10 (D.x p.1) (n p.1) p.2) A = 0}

def MatrixLinearNs30 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data2 σ ι) (n : ℕ), ack 20 σ ≤ n →
  ((fun _ => n) ∈ D.IsMvpolyPolyAbsEqZeroPred8 ↔ (fun _ => n + (ack 20 σ).factorial) ∈ D.IsMvpolyPolyAbsEqZeroPred8)

def IsPrimeZmodLtPred8 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data2 σ ι), ∀ n ∈ D.IsMvpolyPolyAbsEqZeroPred8,
  ∃ (n₀ : ι → ℕ) (V : Finset (ι → ℕ)), (∀ i, n₀ i ≤ ack 30 σ) ∧ (∀ v ∈ V, ∀ i, v i ≤ ack 30 σ) ∧
    (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ n ∈ ArtinGaloisNs2408.cone_2 n₀ V ∧ ArtinGaloisNs2408.cone_2 n₀ V ⊆ D.IsMvpolyPolyAbsEqZeroPred8

end ArtinGaloisNs2964
