import Proofs.General.AuxLemmas289
import Proofs.Computability.Computable23
import Proofs.Computability.Computable37

namespace aux_sym_5167.E.AuxNs377
open aux_sym_5167 aux_sym_5167.E aux_sym_5167.aux_sym_349

theorem aux_lem_11890 : auxDef_13310 := by
  have hC := aux_lem_8361 aux_lem_13508 aux_lem_6421
  refine ⟨(aux_lem_67 (aux_sym_435 2) (aux_lem_67 (aux_sym_435 2) (aux_sym_10502 (aux_sym_828 (aux_sym_435 100000) Computable.id) (aux_sym_435 100000)))).of_eq fun m => rfl,
    fun D P hD hP => ?_⟩
  have aux_sym_1714 : Computable (aux_decl_915 D P) :=
    (hP.comp (aux_sym_828 (aux_sym_828 (aux_sym_435 2) Computable.id) (hD.comp (aux_sym_828 (aux_sym_435 20) (aux_lem_67 Computable.id (aux_sym_435 4)))))).of_eq
      fun k => rfl
  have h_step_9736 : Computable (aux_decl_628 (aux_decl_915 D P)) := (aux_sym_828 (aux_sym_10502 (aux_sym_1714.comp hC) (aux_sym_435 1)) hC).of_eq fun k => rfl
  exact (aux_lem_67 (aux_sym_828 (aux_sym_828 (aux_sym_435 (10 ^ 4)) (aux_lem_67 Computable.id (aux_sym_435 8)))
    (aux_sym_10502 (h_step_9736.comp (aux_sym_828 (aux_sym_435 1000) (aux_lem_67 Computable.id (aux_sym_435 8)))) (aux_sym_435 1))) (aux_sym_435 2)).of_eq fun k => rfl

end aux_sym_5167.E.AuxNs377
