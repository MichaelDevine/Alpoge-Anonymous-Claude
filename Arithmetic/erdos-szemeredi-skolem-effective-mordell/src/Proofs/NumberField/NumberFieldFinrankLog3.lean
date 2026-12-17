module
public import Proofs.NumberField.NumberFieldFinrankNorm3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

theorem aux_lem_30278 (hL : AuxNs1230) (h_step_31185 : auxDef_8338) (aux_sym_9862 : numberFieldDef_170) (h_step_13557 : auxDef_13547)
    (h_step_55664 : AuxNs6223) (aux_sym_9179 : numberFieldDerivationLinearMapDef) (h_step_7441 : numberFieldNormDef_3) (h_step_32577 : numberFieldNormLogDef_2)
    (h_step_26641 : AuxNs965) {G₀ : ℕ → ℕ} (h_step_21497 : numberFieldNormDef G₀) {G : ℕ → ℕ} (h : auxDef_13427 G) : numberFieldFinrankLogDef_119 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := aux_sym_385 hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_21497 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, aux_sym_5944, h_step_2853⟩ := hg {G g}
  refine ⟨Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_7133 h_step_10913 h_step_22731 h_step_54600 r => ?_⟩
  obtain ⟨C, hC⟩ := h_step_2853 h_step_55577 aux_sym_966 aux_sym_7133 h_step_10913 h_step_22731 h_step_54600
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j => ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have h_step_23571 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have h_step_6722 : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d => G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_23571))
  have h_step_14704 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have h_step_1806 : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h_step_6722 (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have aux_sym_10051 : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * aux_sym_966.aux_decl_136 P + C := key
    _ ≤ ε * aux_sym_966.aux_decl_136 P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end aux_sym_5167.AuxNs416.AuxNs973
