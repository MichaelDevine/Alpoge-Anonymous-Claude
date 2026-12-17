module
public import Proofs.Sheaf.SheafNumberFieldFinrank

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368.AuxNs3943
open NumberField Module TopologicalSpace aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 AuxNs4790

theorem aux_lem_23235 (hL : AuxNs1230) (h_step_31185 : auxDef_8338) (aux_sym_9862 : numberFieldDef_170) (h_step_13557 : auxDef_13547)
    (h_step_55664 : AuxNs6223) (aux_sym_9179 : numberFieldDerivationLinearMapDef) (h_step_7441 : numberFieldNormDef_3) (h_step_32577 : AuxNs416.numberFieldNormLogDef_2)
    (h_step_26641 : AuxNs965) (h_step_17875 : AuxNs3527) (h_step_739 : AuxNs4368.numberFieldNormLogDef_2) {G₀ : ℕ → ℕ}
    (h_step_21497 : numberFieldNormDef G₀) {G : ℕ → ℕ} (h : auxDef_7810 G) : sheafNumberFieldFinrankDef_6 := by
  intro k _ _ V K A p Y W c hK hA hYW r ε hε
  obtain ⟨g, hg⟩ := aux_sym_385 (e := auxDef_4561 G) (err := fun g d L ↦ L + G (g + d)) hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179
    h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739 h_step_21497 h k V K A p Y W c hK hA hYW ε hε
  obtain ⟨Z, aux_sym_5944, h_step_2853⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (auxDef_4561 G g))
  refine ⟨Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_4378 aux_sym_3329 h_step_10913 h_step_22731 h_step_5984 h_step_55837 ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_step_2853 h_step_55577 aux_sym_966 aux_sym_4378 aux_sym_3329 h_step_10913 h_step_22731 h_step_5984 h_step_55837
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

theorem aux_lem_22799 (hL : AuxNs1230) (h_step_31185 : auxDef_8338) (aux_sym_9862 : numberFieldDef_170)
    (h_step_13557 : auxDef_13547) (h_step_55664 : AuxNs6223) (aux_sym_9179 : numberFieldDerivationLinearMapDef) (h_step_7441 : numberFieldNormDef_3)
    (h_step_32577 : AuxNs416.numberFieldNormLogDef_2) (h_step_26641 : AuxNs965) (h_step_17875 : AuxNs3527)
    (h_step_739 : AuxNs4368.numberFieldNormLogDef_2) {G₀ : ℕ → ℕ} (h_step_21497 : numberFieldNormDef G₀) {G : ℕ → ℕ}
    (h : auxDef_11018 G) : sheafNumberFieldFinrankDef_7 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := aux_sym_385 hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739 h_step_21497 h k V K A p
    Y W c hK hA hYW ε hε
  obtain ⟨Z, aux_sym_5944, h_step_2853⟩ := hg {G g}
  refine ⟨Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_4378 aux_sym_3329 h_step_10913 h_step_22731 h_step_5984 h_step_55837 r ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_step_2853 h_step_55577 aux_sym_966 aux_sym_4378 aux_sym_3329 h_step_10913 h_step_22731 h_step_5984 h_step_55837
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j ↦ ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have h_step_23571 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have h_step_6722 : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d ↦ G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_23571))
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

end aux_sym_5167.AuxNs416.AuxNs4368.AuxNs3943

namespace aux_sym_5167.AuxNs416.AuxNs4368

theorem aux_lem_1712 : AuxNs3943 :=
  fun hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739 _ h_step_21497 _ ↦
    ⟨AuxNs3943.aux_lem_23235 hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739 h_step_21497,
      AuxNs3943.aux_lem_22799 hL h_step_31185 aux_sym_9862 h_step_13557 h_step_55664 aux_sym_9179 h_step_7441 h_step_32577 h_step_26641 h_step_17875 h_step_739
        h_step_21497⟩

end aux_sym_5167.AuxNs416.AuxNs4368
