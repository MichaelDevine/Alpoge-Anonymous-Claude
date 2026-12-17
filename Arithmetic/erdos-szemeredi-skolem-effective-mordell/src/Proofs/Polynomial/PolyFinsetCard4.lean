module

public import Proofs.WittVector.WittNumberFieldPlace9

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

theorem aux_lem_30683 : auxDef_1662 := by
  intro h_step_5932 h_step_32330 k A _ _ _ F α s b ν Q r e e' hr hQ hν aux_sym_5102
  obtain ⟨hmono, -, hmul⟩ := h_step_5932 k A F
  have hC := (h_step_32330 k A F).2.1
  classical
  have key : ∀ t : Finset α, (∀ i ∈ t, ν i ∈ F.level e') → (∀ i ∈ t, ν i * Q.eval (b i) = 1) →
      ∃ V ∈ polySubmoduleCoeffDef F (t.card * (e + e')), (∏ i ∈ t, (X - C (b i))) ∣ 1 - V * Q := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨0, zero_mem _, by simp⟩
    | insert i t hi ih =>
      intro hν aux_sym_5102
      obtain ⟨V, hV, hdvd⟩ := ih (fun j hj => hν j (Finset.mem_insert_of_mem hj))
        (fun j hj => aux_sym_5102 j (Finset.mem_insert_of_mem hj))
      have h_step_8371 := hC _ _ (hν i (Finset.mem_insert_self i t))
      refine ⟨V + C (ν i) - V * C (ν i) * Q, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi]
        refine sub_mem (add_mem (hmono (by nlinarith) hV) (hmono (by nlinarith) h_step_8371)) ?_
        exact hmono (le_of_eq (by ring)) (hmul _ _ _ _ (hmul _ _ _ _ hV h_step_8371) hQ)
      · have aux_sym_8385 : X - C (b i) ∣ 1 - C (ν i) * Q := by
          rw [dvd_iff_isRoot]
          simp [aux_sym_5102 i (Finset.mem_insert_self i t)]
        rw [Finset.prod_insert hi,
          show 1 - (V + C (ν i) - V * C (ν i) * Q) * Q = (1 - C (ν i) * Q) * (1 - V * Q) by ring]
        exact mul_dvd_mul aux_sym_8385 hdvd
  obtain ⟨V, hV, hdvd⟩ := key s hν aux_sym_5102
  exact ⟨V, hmono (Nat.mul_le_mul_right _ hr) hV, hdvd⟩

end aux_sym_5167.aux_sym_3096.AuxNs150
