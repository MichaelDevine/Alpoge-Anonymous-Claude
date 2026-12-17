module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly94
public import Mathlib.Computability.Partrec

@[expose] public section

namespace AuxNs3019.AuxNs4389

theorem computable_lem_488 (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.computableDef_3) {G : ℕ → ℕ} (hG : Computable G)
    (i : ℕ) : Computable (aux_sym_5167.V.aux_sym_7037.aux_sym_1727^[i] G) := by
  induction i with
  | zero => exact hG
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact aux_sym_5952 _ ih

theorem computable_lem_423 {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) :=
  hG.comp Primrec.nat_add.to_comp

end AuxNs3019.AuxNs4389
