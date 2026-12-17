import Proofs.Computability.Computable30
import Proofs.General.Sum8
import Proofs.General.Sum7

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

private theorem aux_lem_18006 {G : ℕ → ℕ} (h : aux_sym_8606 G) (loc : AuxNs5983 G aux_sym_141) (aux_sym_8261 : AuxNs6852 G)
    {G' : ℕ → ℕ} (hG : ∀ b, aux_sym_1727 G b ≤ G' b) : auxDef_3679 G' := by
  have k := AuxNs2937.aux_sym_6007
  have t := AuxNs2937.aux_lem_8265
  have up : ∀ {i : ℕ}, i ≤ 99 → ∀ b, G^[99 ^ i] b ≤ G' b := fun hi b =>
    (h.aux_sym_1554 hi b).trans (hG b)
  have aux_sym_4897 : AuxNs5983 G^[99 ^ 0] AuxStruct276 := fun _ h' => (loc _ h').1
  have fr := h.aux_lem_28837 0 fun _ h' => t.frames k.le _ _ h' (aux_sym_4897.at h 0).2.2.1 (aux_sym_4897.at h 0).2.2.2.1 aux_sym_8261
  have aux_sym_9137 := h.aux_lem_28837 1 fun _ h' => t.quot _ _ h' (aux_sym_4897.at h 1).2.2.1 (fr.at h 1)
  have tm := h.aux_lem_28837 2 fun _ h' => t.aux_sym_10853 _ _ h' (aux_sym_9137.at h 2)
  have aux_sym_5926 := h.aux_lem_28837 1 fun _ h' => t.field _ _ h' (aux_sym_4897.at h 1).1 (aux_sym_4897.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have aux_sym_10892 := h.aux_lem_28837 2 fun _ h' => t.aux_sym_1833 k.sum k.count _ _ h' (aux_sym_4897.at h 2).1 (aux_sym_4897.at h 2).2.2.2.2.2.2.2.1
    (aux_sym_4897.at h 2).2.2.2.2.2.2.2.2.2 (aux_sym_5926.at h 2)
  exact ⟨fr _ (up (by norm_num)), tm _ (up (by norm_num)), t.aux_sym_4057 k.dual k.ext _ (aux_sym_10892 _ (up (by norm_num)))⟩

theorem aux_lem_19249 (h_step_3377 : AuxNs2668) : auxDef_9066 := by
  intro A base G' hG'
  have ⟨hA, _, loc, _⟩ := base
  have aux_sym_8261 : AuxNs6852 (aux_sym_1727^[8] A) := h_step_3377 A base _ fun _ => le_rfl
  have hG : ∀ b, aux_sym_1727 (aux_sym_1727^[8] A) b ≤ G' b := fun b => by
    have := hG' b
    rwa [Function.iterate_succ_apply'] at this
  exact aux_lem_18006 (hA.aux_sym_9103 8) (aux_lem_19701 hA loc 8) aux_sym_8261 hG

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
