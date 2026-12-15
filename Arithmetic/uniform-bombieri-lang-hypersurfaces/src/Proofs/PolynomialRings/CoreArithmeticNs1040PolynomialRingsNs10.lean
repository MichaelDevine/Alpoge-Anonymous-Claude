import Proofs.ArtinGalois.PolynomialRingsNsArtinGaloisStruct462
set_option autoImplicit false

namespace CoreArithmeticNs1040
open PolynomialRingsNs

def PolynomialRingsNs10 (σ : ℕ) (a : ArtinGaloisStruct462) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure Data2 (σ : ℕ) where
  N : ℕ
  d : ℕ
  f : PolynomialRingsNs582 N d
  x : Fin (N + 1) → ArtinGaloisStruct462
  W : Set (MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462)
  dim : N ≤ σ
  deg : 2 ≤ d ∧ d ≤ σ
  map : ∀ j m, PolynomialRingsNs10 σ ((f.F j).coeff m)
  point : x ≠ 0 ∧ ∀ j, PolynomialRingsNs10 σ (x j)
  forms : IsMvpolyPolyMvpolyExistsPred10 W
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, PolynomialRingsNs10 σ (A.coeff m)

def IsAbsEventuallyPred (G : ℕ → ℕ) : Prop := ∀ (σ : ℕ) (D : Data2 σ) (n : ℕ), G σ ≤ n →
  (n ∈ D.f.IsMvpolyPolyAbsEqZeroPred8 D.x D.W ↔ n + (G σ).factorial ∈ D.f.IsMvpolyPolyAbsEqZeroPred8 D.x D.W)

def PolynomialRingsNs966 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ IsAbsEventuallyPred G

end CoreArithmeticNs1040
