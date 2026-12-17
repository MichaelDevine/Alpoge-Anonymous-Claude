import Mathlib

namespace AuxNs1944

open Height
section Jacobian
variable {Ω : Type} [Field Ω]

def aux_sym_34 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev aux_sym_4014 := AlgebraicClosure ℚ

abbrev AuxStruct297 := IntermediateField ℚ aux_sym_4014

noncomputable abbrev AuxNs181 (k : AuxStruct297) := aux_sym_34 (k : Set aux_sym_4014)

def ringHomPrimeNormDef_7 {p : ℕ} [Fact p.Prime] (e : aux_sym_4014 →+* PadicAlgCl p) (q : ℕ) (g : RingAut aux_sym_4014) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def ringHomPrimeDef_5 (m : ℕ) (g : RingAut aux_sym_4014) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : aux_sym_4014 →+* PadicAlgCl p), m < p ∧ ringHomPrimeNormDef_7 e 1 g

def subgroupFinsetDef_9 {k : AuxStruct297} (N : Subgroup (AuxNs181 k)) : Prop :=
  ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end AuxNs1944
