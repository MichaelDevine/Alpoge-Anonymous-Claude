import Proofs.General.AuxModule145

namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167

theorem aux_lem_1070 : auxDef_10852 := by
  intro aux_sym_7415 par cert h_step_12456 B hB j hj
  obtain ⟨aux_sym_10411, hunit, hsize, h_step_30186⟩ := par j hj
  have h_step_32633 : 1 ≤ depth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (aux_sym_303 j : ℝ) / Real.log 2 := by
    have : (1000 : ℝ) ≤ aux_sym_303 j := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have h_step_35614 : AuxNs5881 (aux_decl_356 j) (depth j) (auxDef_2848 j) (auxDef_9395 j)
      (aux_sym_9444.aux_decl_936 2 (depth j) (auxDef_9395 j)) :=
    cert _ _ _ (5 * aux_sym_303 j) _ _ hT h_step_32633 (by omega) (by unfold auxDef_9395; omega)
      (aux_sym_7415 (auxDef_1745 j) (aux_sym_303 j) hunit)
  have h_step_31614 := hB (auxDef_13443 (aux_decl_356 j)) (Fin 3) (aux_sym_9762 (aux_decl_356 j)) (depth j + 1) 2
    (3 * aux_decl_356 j + 5) (size j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) h_step_30186 (by omega)
  refine h_step_12456 j (aux_decl_356 j) (depth j) (auxDef_2848 j) (auxDef_9395 j) _ (size j) _ (by omega)
    (by unfold aux_decl_356; omega) h_step_32633 (by unfold auxDef_9395; omega) aux_sym_10411 le_rfl
    (by unfold aux_sym_8016; omega) h_step_35614 ?_
  exact AuxStruct12.mono h_step_31614 (by unfold aux_sym_8016; omega) (by unfold aux_sym_8016; omega)

end aux_sym_4781.AuxNs2032.AuxNs5978
