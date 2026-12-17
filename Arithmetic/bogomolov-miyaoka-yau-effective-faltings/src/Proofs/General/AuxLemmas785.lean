import Proofs.Submodule.FinrankSubmoduleEq

namespace aux_sym_5167.AuxNs6291

theorem aux_lem_31097 : auxDef_10618 := by
  intro hR1 h_step_9421 h_step_47733 hN hI hL hC k F _ _ _ _ Φ E
  obtain ⟨γ, hγ⟩ := hR1 k F
  have h0 := (hγ 0).2
  rw [h_step_9421 k F Φ 0, sub_zero, finrank_eq_lem_5 hN hI hC] at h0
  have hd : (0 : AuxNs84 k F).aux_sym_377 = 0 := by unfold AuxNs84.aux_sym_377; simp
  rw [hd] at h0
  have hg : (aux_sym_2928 k F : ℤ) = γ := by
    unfold aux_sym_2928
    rw [h_step_47733 k F Φ]
    push_cast at h0
    linarith
  have hE := (hγ E).2
  rw [h_step_9421 k F Φ E] at hE
  rw [hg]
  exact hE

end aux_sym_5167.AuxNs6291
