import Proofs.NumberField.NumberFieldPlaceMvpolyDefs2
import Proofs.NumberField.NumberFieldMvpolyMatrix6

namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349

theorem aux_lem_2031 : numberFieldDef_149 := fun F _ _ => aux_sym_5167.aux_sym_349.aux_le_lem_4573 F

theorem aux_le_lem_4578 (d r : ℕ) : (5 : ℝ) ≤ auxDef_4394 d r := by
  have h1 : 1 ≤ (d + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos d)
  have h : 5 ≤ auxDef_4394 d r := by
    simp only [auxDef_4394, auxDef_12330]
    nlinarith [h1, Nat.zero_le ((d + 1) * r ^ 4)]
  exact_mod_cast h

theorem aux_lem_22488 (h_step_6363 : numberFieldDef_149) (h_step_14542 : aux_sym_388) (h_step_5290 : AuxNs4832) : numberFieldFinrankDef_95 auxDef_4394 := by
  intro F _ _ d r hd hr δ x aux_sym_6035 hδ1 _ _ aux_sym_3898 h_step_34892
  subst hd
  have hl : 1 ≤ aux_sym_7133 F := h_step_6363 F
  have h5 : (5 : ℝ) ≤ auxDef_4394 (finrank ℚ F) r * aux_sym_7133 F :=
    le_trans (aux_le_lem_4578 _ r) (le_mul_of_one_le_right (by positivity) hl)
  obtain ⟨X, h_step_54353, hX1, h_step_13688, h_step_51427, h_step_22154⟩ := h_step_14542 F x δ aux_sym_6035.le hδ1 aux_sym_3898 (le_trans h5 h_step_34892)
  obtain ⟨z, hz⟩ := h_step_5290 F r hr (δ / 2 ^ (finrank ℚ F + 2)) X h_step_54353 hX1 h_step_13688 h_step_22154 (le_trans h_step_34892 h_step_51427)
  exact ⟨aux_sym_4157.ht X, z, h_step_51427, hz⟩

theorem aux_lem_29316 (aux_sym_9300 : AuxNs5622) (hU : numberFieldFinrankDef_49) (hL : numberFieldFinrankNormDef_2) : numberFieldFinrankDef_67 := by
  intro F _ _ r hr δ X R h_step_30675 hg h_step_34892
  obtain ⟨aux_sym_3246, h_step_34843, hunit, h_step_41736⟩ := hU F r hr X R h_step_30675 h_step_34892
  obtain ⟨hc, hm, hnc, hlo, hhi⟩ := hL F r hr δ X R h_step_30675 hg h_step_34892
  exact ⟨aux_sym_9300 F r R, ⟨hc, hm⟩, aux_sym_3246, h_step_34843, hunit, h_step_41736, hnc, hlo, hhi⟩

theorem aux_lem_20177 (hR : numberFieldDef_80) (hS : numberFieldFinrankDef_67) : AuxNs4832 := by
  intro F _ _ r hr δ X h_step_54353 hX1 h_step_13688 hg h_step_34892
  obtain ⟨R, h_step_30675⟩ := hR F r hr X h_step_54353 hX1 h_step_13688
  exact ⟨auxDef_2471 R, hS F r hr δ X R h_step_30675 hg h_step_34892⟩

theorem aux_lem_19856 (h_step_56133 : auxDef_4380) (hMk : numberFieldPlaceIdealDef_2) (h_step_20790 : numberFieldPlaceFinrankDef_88) (h_step_27543 : auxDef_917)
    (hSo : logSumProdDef) (h_step_37778 : numberFieldFinrankIdealDef) (hHL : aux_decl_646) (hPN : numberFieldDef_157) (h_step_29835 : complexNormDef_17) (aux_sym_9300 : AuxNs5622)
    (h_step_31056 : auxDef_9784) (h_step_14542 : auxDef_13717) (h_step_10557 : auxDef_7303) (hSp : auxDef_12652) (h_step_38269 : auxDef_7503)
    (h_step_28934 : auxDef_2263) (hSU : auxDef_6232) (aux_sym_9614 : auxDef_14099) : numberFieldFinrankDef_95 auxDef_4394 :=
  aux_lem_22488 aux_lem_2031 (h_step_14542 (h_step_31056 hHL) hPN h_step_29835)
    (aux_lem_20177 (h_step_28934 (h_step_10557 hMk h_step_20790 h_step_56133) h_step_27543 (hSp hSo hMk h_step_56133) (h_step_38269 hMk h_step_56133) h_step_37778) (aux_lem_29316 aux_sym_9300 (hSU h_step_56133) (aux_sym_9614 h_step_56133)))

end aux_sym_5167.F
