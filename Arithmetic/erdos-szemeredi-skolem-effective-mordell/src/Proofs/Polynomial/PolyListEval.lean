module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

theorem aux_lem_26575 : auxDef_4868 := by
  intro hb
  refine ⟨fun k A _ _ _ F L G n hL hG => ?_, fun A A' _ _ f L G => ?_⟩
  · induction L generalizing G with
    | nil => exact zero_mem _
    | cons b L ih =>
      have hb₁ : b ∈ F.level 1 := hL b List.mem_cons_self
      cases L with
      | nil => exact (hb k A F).2.2.2.1 n b G hb₁ hG
      | cons c L =>
        rw [polyListEvalDef]
        exact ih _ (fun d hd => hL d (List.mem_cons_of_mem b hd))
          ((hb k A F).2.2.2.2 n b G hb₁ hG)
  · induction L generalizing G with
    | nil => simp [polyListEvalDef]
    | cons b L ih =>
      cases L with
      | nil => simp [polyListEvalDef, eval_map, eval₂_at_apply]
      | cons c L =>
        rw [polyListEvalDef, ih]
        simp only [List.map_cons, polyListEvalDef, map_divByMonic f (monic_X_sub_C b),
          Polynomial.map_sub, map_X, map_C]

end aux_sym_5167.aux_sym_3096.AuxNs150
