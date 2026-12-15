module
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmetic1010

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

theorem core_arithmetic_prop_lem_3720 (hL : WittSubspaceNs188) (h_le_hyp_8720 : PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338) (h_step_hyp_15350 : AbelianHeightsStruct226)
    (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262) (h_step_hyp_36902 : LogAbsStruct2)
    (h_step_hyp_30178 : SchemesCurvesNs120) {G₀ : ℕ → ℕ} (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀) {G : ℕ → ℕ} (h : IsCoreArithmeticEqPred1300 G) : CoreArithmeticStruct320 := by
  intro k _ _ V K A p D hK hA hD r ε hε
  obtain ⟨g, hg⟩ := witt_subspace_exists_lem_6 (e := wittSubspaceDef_390 G) (err := fun g d L ↦ L + G (g + d)) hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight
    h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_24266 h k V K A p D hK hA hD ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_le_hyp_776⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (wittSubspaceDef_390 G g))
  refine ⟨Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 discrLogAbsDef_6 h_eq_hyp_1922 h_step_hyp_25724 h_le_hyp_15032 ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_le_hyp_776 h_step_hyp_62784 abelianHeightsDef_64 discrLogAbsDef_6 h_eq_hyp_1922 h_step_hyp_25724 h_le_hyp_15032
  set M : ℕ := (Finset.range (r * finrank ℚ k + 1)).sup fun d ↦ G (g + d) with hM
  refine ⟨C + Real.log |(discr k : ℝ)| + M, fun F _ _ _ hF P hP T j ↦ ?_⟩
  have IsPolyCoeffNatDegLePred6 : finrank ℚ F ≤ r * finrank ℚ k := by
    rw [← Module.finrank_mul_finrank ℚ k F, mul_comm]
    exact Nat.mul_le_mul_right _ hF
  have h_step_hyp_9060 : finrank ℚ F ∈ Finset.range (r * finrank ℚ k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le IsPolyCoeffNatDegLePred6)
  have h_finrank_le_hyp_18 : G (g + finrank ℚ F) ≤ M := Finset.le_sup (f := fun d ↦ G (g + d)) h_step_hyp_9060
  have hbound := hC F P hP (Finset.mem_image_of_mem _ h_step_hyp_9060) T j
  have log_height_le_lem_26 : (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ M := by
    rcases Nat.eq_zero_or_pos (finrank k F) with h0 | hpos
    · rw [h0, Nat.cast_zero, div_zero]; positivity
    · calc (G (g + finrank ℚ F) : ℝ) / finrank k F ≤ G (g + finrank ℚ F) :=
            div_le_self (by positivity) (by exact_mod_cast hpos)
        _ ≤ M := by exact_mod_cast h_finrank_le_hyp_18
  simp only [add_div] at hbound
  unfold discrFinrankLogDef_2
  linarith

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
