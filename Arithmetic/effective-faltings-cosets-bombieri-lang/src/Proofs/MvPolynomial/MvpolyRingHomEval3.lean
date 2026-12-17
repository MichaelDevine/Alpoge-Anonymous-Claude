module
public import Proofs.NumberField.NumberFieldMvpolyPoly96

@[expose] public section

namespace AuxNs3019

open MvPolynomial AuxNs5658

theorem aux_lem_27774 : evalDef_19 := by
  intro F _ d f i x
  induction i with
  | zero => ext e; simp [mvpolyDef_14]
  | succ i ih =>
    ext e
    rw [Function.iterate_succ_apply', ih]
    exact (eval₂Hom_bind₁ (RingHom.id F) x (f.mvpolyDef_14 i) (f.form e)).symm

end AuxNs3019
