import Mathlib

namespace ArtinGaloisNs790

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def ConvexMeasureConeNs2 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

abbrev AlgClosureLoc10 := IntermediateField ℚ AlgebraicNumbers

noncomputable abbrev CoreArithmeticNs92 (k : AlgClosureLoc10) := ConvexMeasureConeNs2 (k : Set AlgebraicNumbers)

def IsNormAbsPrimeLePred {p : ℕ} [Fact p.Prime] (e : AlgebraicNumbers →+* PadicAlgCl p) (q : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def IsPrimeExistsPred200 (m : ℕ) (g : RingAut AlgebraicNumbers) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgebraicNumbers →+* PadicAlgCl p), m < p ∧ IsNormAbsPrimeLePred e 1 g

def IsArtinGaloisExistsPred498 {k : AlgClosureLoc10} (N : Subgroup (CoreArithmeticNs92 k)) : Prop :=
  ∃ S : Finset AlgebraicNumbers, ∀ g : CoreArithmeticNs92 k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end ArtinGaloisNs790
