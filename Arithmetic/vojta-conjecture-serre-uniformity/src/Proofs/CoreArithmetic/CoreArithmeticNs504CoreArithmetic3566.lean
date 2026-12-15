module
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmetic1010

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

theorem core_arithmetic_prop_lem_3566 (hL : WittSubspaceNs188) (h_le_hyp_8720 : PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338) (h_step_hyp_15350 : AbelianHeightsStruct226)
    (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262) (h_step_hyp_36902 : LogAbsStruct2)
    (h_step_hyp_30178 : SchemesCurvesNs120) {G₀ : ℕ → ℕ} (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀) {G : ℕ → ℕ} (h : IsCoreArithmeticEqPred2884 G) : CoreArithmeticStruct510 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := witt_subspace_exists_lem_6 hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_24266 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_le_hyp_776⟩ := hg {G g}
  refine ⟨Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 discrLogAbsDef_6 h_eq_hyp_1922 h_step_hyp_25724 h_le_hyp_15032 r => ?_⟩
  obtain ⟨C, hC⟩ := h_le_hyp_776 h_step_hyp_62784 abelianHeightsDef_64 discrLogAbsDef_6 h_eq_hyp_1922 h_step_hyp_25724 h_le_hyp_15032
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j => ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d => G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have h_eq_hyp_4166 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have h_finrank_le_hyp_18 : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d => G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le h_eq_hyp_4166))
  have h_le_hyp_4022 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))
  have key := hC F P hP (Finset.mem_singleton_self _) T j
  have hX : 0 ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) := by positivity
  have h_sum_hyp_8 : (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F ≤ M * (1 + L) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h_finrank_le_hyp_18 (by linarith))
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | h0
    · rw [h0, Nat.cast_zero, div_zero]
      exact hX
    · exact div_le_self hX (by exact_mod_cast h0)
  have prop_fld_2190 : C ≤ max C 0 * (1 + L) :=
    (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (by linarith))
  calc _ ≤ (G (g + finrank ℚ F) : ℝ) * (1 + L) / finrank k F + ε * abelianHeightsDef_64.height_2 P + C := key
    _ ≤ ε * abelianHeightsDef_64.height_2 P + ((M : ℝ) + max C 0) * (1 + L) := by rw [add_mul]; linarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
