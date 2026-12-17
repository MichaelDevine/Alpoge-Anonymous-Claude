module
public import Proofs.Computability.Computable30
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly70

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

namespace AuxNs748

theorem aux_lem_20715 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (i : ℕ) (h : ∀ b, aux_sym_1727^[i + 1] G b ≤ G' b) :
    Lift (aux_sym_1727^[i] G) G' := by
  refine ⟨hG.aux_sym_9103 i, fun b => ?_⟩
  have hl : (aux_sym_1727^[i] G)^[99] b ≤ aux_sym_1727 (aux_sym_1727^[i] G) b := by
    simpa using (hG.aux_sym_9103 i).aux_sym_1554 (i := 1) (by norm_num) b
  rw [← Function.iterate_succ_apply' aux_sym_1727 i G] at hl
  exact hl.trans (h b)

end AuxNs748

open AuxNs748 in
theorem aux_lem_7753 (all : auxDef_9066) : AuxNs748 := by
  intro A hA G' hG'
  have h_step_46249 : aux_sym_141 (aux_sym_1727^[9] A) := hA.2.2.1 _ fun b => by simpa using hA.1.aux_sym_4452 0 9 b
  exact aux_sym_340.aux_lem_31466 _ _ (aux_lem_20715 hA.1 9 hG') h_step_46249.1.1 h_step_46249.1.2.2.2.2.2.2.2.2.1
    (all A hA _ fun _ => le_rfl).1

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
