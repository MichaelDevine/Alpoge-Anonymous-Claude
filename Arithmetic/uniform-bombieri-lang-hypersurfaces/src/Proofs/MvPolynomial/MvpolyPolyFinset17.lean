import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Algebra.Rat
set_option autoImplicit false

namespace AuxNs5292

def aux_decl_194 {ι : Type} (n₀ : ι → ℕ) (V : Finset (ι → ℕ)) : Set (ι → ℕ) :=
  {n | ∃ m : (ι → ℕ) → ℕ, ∀ i, n i = n₀ i + ∑ v ∈ V, m v * v i}

def auxDef_11902 {ι : Type} (S : Set (ι → ℕ)) : Prop :=
  ∃ T : Finset ((ι → ℕ) × Finset (ι → ℕ)),
    (∀ p ∈ T, ∀ v ∈ p.2, ∀ v' ∈ p.2, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ S = ⋃ p ∈ T, aux_decl_194 p.1 p.2

def mvpolyPolyEvalDef (k : Type) [Field k] : Prop := ∀ (ι : Type) [Fintype ι] (f : ι → Polynomial k) (x : ι → k)
  (W : Set (MvPolynomial ι k)), (∀ i, 2 ≤ (f i).natDegree) →
  auxDef_11902 {n : ι → ℕ | ∀ A ∈ W, MvPolynomial.eval (fun i => (fun a => (f i).eval a)^[n i] (x i)) A = 0}

def AuxNs257 : Prop := mvpolyPolyEvalDef (AlgebraicClosure ℚ)

end AuxNs5292
