module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane

def CoreArithmeticNs1940 (N : ℕ) (I : AddSubgroup ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (A : ℕ) (β : ℕ → ℂ), (∀ n, β n ∈ I) ∧ PolynomialRingsNs2194 N A f β

def polynomialRingsDef_608 (S : Subring ℂ) (l : ℕ) : AddSubgroup ℂ where
  carrier := {x | ∃ c ∈ S, x = l * c}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, by ring⟩
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, S.neg_mem ha, by ring⟩

def PolynomialRingsNs242 {σ : Type*} (N : ℕ) (I : AddSubgroup ℂ) (P : ℍ → MvPolynomial σ ℂ) : Prop :=
  ∀ m, CoreArithmeticNs1940 N I fun τ => (P τ).coeff m

noncomputable def matrixSumDef_24 (N A l r : ℕ) (c : ℕ → ℂ) (τ : ℍ) : ℂ :=
  (Function.Periodic.qParam N τ ^ A)⁻¹ * ∑' s, c (l * s + r) * Function.Periodic.qParam N τ ^ s

def matrixPrimeSumDef_2 {R : Type*} [CommRing R] (l : ℕ) (t : R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun s i => if (s : ℕ) = i + 1 then 1 else if (s : ℕ) = 0 ∧ (i : ℕ) + 1 = l then t else 0

def mvpolyPolyMatrixDef_68 {R : Type*} [CommRing R] (l : ℕ) (t : R) (g : Fin l → R) :
    Matrix (Fin l) (Fin l) R :=
  ∑ r, g r • matrixPrimeSumDef_2 l t ^ (r : ℕ)

noncomputable def zmodDef_274 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  abelianHeightsDef_274 k p * absZmodDef_24 k p v τ

end Corollaries
