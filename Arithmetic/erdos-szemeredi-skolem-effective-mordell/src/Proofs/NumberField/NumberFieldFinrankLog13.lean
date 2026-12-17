module
public import Proofs.NumberField.NumberFieldFinrankNorm3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs973
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

theorem aux_lem_31638 (hL : AuxNs1230) (h_step_31185 : auxDef_8338) (aux_sym_9862 : numberFieldDef_170) (h_step_13557 : auxDef_13547)
    (h_step_55664 : AuxNs6223) (aux_sym_9179 : numberFieldDerivationLinearMapDef) (h_step_7441 : numberFieldNormDef_3) (h_step_32577 : numberFieldNormLogDef_2)
    (h_step_26641 : AuxNs965) {G₀ : ℕ → ℕ} (h_step_21497 : numberFieldNormDef G₀) {G : ℕ → ℕ} (h : auxDef_6118 G) : numberFieldFinrankFinsetDef_19 := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := aux_sym_385 (e := auxDef_4561 G) (err := fun g d L ↦ L + G (g + d)) hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179
    h_step_7441 h_step_32577 h_step_26641 h_step_21497 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, aux_sym_5944, h_step_2853⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (auxDef_4561 G g))
  refine ⟨Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_7133 h_step_10913 h_step_22731 h_step_54600 ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_step_2853 h_step_55577 aux_sym_966 aux_sym_7133 h_step_10913 h_step_22731 h_step_54600
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have aux_sym_8921 : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have h_step_7966 : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le aux_sym_8921)
  have h_step_6722 : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) h_step_7966
  have hbound := hC F P hP (Finset.mem_image_of_mem _ h_step_7966) T j
  have aux_sym_2075 : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast h_step_6722
  simp only [add_div] at hbound
  unfold numberFieldFinrankLogDef_100
  linarith

end aux_sym_5167.AuxNs416.AuxNs973
