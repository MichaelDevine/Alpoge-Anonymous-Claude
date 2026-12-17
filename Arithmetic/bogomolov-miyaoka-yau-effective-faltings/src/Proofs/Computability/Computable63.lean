import Proofs.Computability.Computable55
import Proofs.General.AuxLemmas835
import Proofs.General.AuxLemmas844
import Proofs.General.AuxLemmas880
import Proofs.General.AuxLemmas706

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_279 aux_sym_5167.V.aux_sym_7037

theorem aux_lem_847 (p : AuxNs5867) (s : AuxNs1675) (aux_sym_4531 : intermediateFieldDerivationAlgHomDef) : computableDef_19 := by
  have c := AuxNs6255.aux_sym_7389
  have h := (aux_sym_9494 p s aux_lem_16388 c.fld_1313 (c.aux_sym_8419 AuxNs3056 aux_lem_16388
    (aux_lem_20685 AuxNs3056 aux_lem_16388) c.fld_1313 (c.aux_sym_6472 AuxNs3056)
    (c.aux_sym_3678 AuxNs3056) c.fld_346) aux_sym_4531 (G := aux_sym_6159.auxDef_10187)
    (AuxNs105.AuxNs2938.AuxNs3168.aux_sym_4663.1.aux_sym_9103 3) fun _ => le_rfl).1 aux_sym_6159.aux_decl_435.2.2.1
  have eq : auxDef_11712 = aux_sym_1727^[11] aux_sym_6159.auxDef_10187 := by
    rw [auxDef_11712, aux_sym_6159.auxDef_10187, V.AuxNs1934.auxDef_12757, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (aux_sym_1727^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact AuxNs1280.aux_sym_6007.aux_sym_7016 _ ih
  rw [computableDef_19, eq]
  exact ⟨all _ aux_sym_6159.aux_decl_435.2.1 11, h _ fun _ => le_rfl⟩

end aux_sym_5167.aux_sym_7962.AuxNs2938
