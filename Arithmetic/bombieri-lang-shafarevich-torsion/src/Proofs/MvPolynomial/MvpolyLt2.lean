import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
set_option autoImplicit false

namespace aux_sym_10004.AuxNs3998
open MvPolynomial AuxNs

theorem aux_sym_7730.aux_sym_233 {κ : Type} [Field κ] {m : ℕ} {ι : Fin 3 → aux_sym_7951 κ 1} {q : aux_sym_7951 κ 2} (h : aux_sym_7730 m ι q) : 0 < m :=
  Nat.pos_of_ne_zero fun e => by
    have := totalDegree_eq_zero_iff_eq_C.1 ((h.hom.2.totalDegree h.prime.ne_zero).trans e)
    exact h.prime.not_unit (this ▸ (Ne.isUnit fun h0 => h.prime.ne_zero (by rw [this, h0, map_zero])).map C)

end aux_sym_10004.AuxNs3998
