import Proofs.General.AuxLemmas921
import Proofs.General.AuxLemmas883
import Proofs.General.AuxLemmas962
import Proofs.General.AuxLemmas849
import Proofs.Computability.Computable53

namespace aux_sym_5167.aux_sym_7962.Cone
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168

theorem aux_eq_lem_795 : (aux_sym_1727^[20] fun b => ack (4 * b + 21) (b + 5)) = aux_sym_1727^[10] auxDef_12757 := by
  rw [auxDef_12757, ← Function.iterate_add_apply]

theorem aux_lem_10134 : aux_sym_8606 (aux_sym_1727^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  rw [aux_eq_lem_795]
  exact aux_sym_4663.1.aux_sym_9103 10

theorem computable_lem_96 : Computable (aux_sym_1727^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (aux_sym_1727^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact aux_sym_1529 _ ih
  rw [aux_eq_lem_795]
  exact all _ aux_sym_4663.2.1 10

theorem aux_lem_29980 : AuxNs5983 (aux_sym_1727^[20] fun b => ack (4 * b + 21) (b + 5)) auxDef_14184 := by
  rw [aux_eq_lem_795]
  exact aux_lem_21376 AuxNs2938.aux_sym_7389 aux_sym_7389 aux_sym_4663.1 (fun _ => le_rfl)
    (aux_sym_4663.2.2 _ fun _ => le_rfl).all.1

end aux_sym_5167.aux_sym_7962.Cone
