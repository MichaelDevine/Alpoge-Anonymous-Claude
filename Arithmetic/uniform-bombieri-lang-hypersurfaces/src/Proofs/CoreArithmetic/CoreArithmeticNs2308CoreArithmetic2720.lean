module
public import Proofs.CoreArithmetic.CoreArithmeticNs2308CoreArithmetic2066

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs2308
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

theorem core_arithmetic_prop_lem_2720 (hL : WittSubspaceNs188) (h_le_hyp_8720 : PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338) (h_step_hyp_15350 : AbelianHeightsStruct226)
    (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262) (h_step_hyp_36902 : CompleteVarieties.LogAbsStruct2)
    (h_step_hyp_30178 : SchemesCurvesNs120) (h_step_hyp_20206 : SchemesCurvesNs508) (h_step_hyp_894 : CoreArithmeticNs2554.LogAbsStruct2) {G₀ : ℕ → ℕ}
    (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀) {G : ℕ → ℕ} (h : IsSchemesCurvesEqPred234 G) : IdealStruct84 := by
  intro k _ _ V K A p Y W c hK hA hYW r ε hε
  obtain ⟨g, hg⟩ := witt_subspace_exists_lem_6 (e := wittSubspaceDef_390 G) (err := fun g d L ↦ L + G (g + d)) hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight
    h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894 h_step_hyp_24266 h k V K A p Y W c hK hA hYW ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_le_hyp_776⟩ := hg ((Finset.range (r * finrank ℚ k + 1)).image (wittSubspaceDef_390 G g))
  refine ⟨Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 ideal_mem_lem_64 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 h_le_hyp_15380 ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_le_hyp_776 h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 ideal_mem_lem_64 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 h_le_hyp_15380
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

theorem core_arithmetic_prop_lem_2668 (hL : WittSubspaceNs188) (h_le_hyp_8720 : PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338)
    (h_step_hyp_15350 : AbelianHeightsStruct226) (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262)
    (h_step_hyp_36902 : CompleteVarieties.LogAbsStruct2) (h_step_hyp_30178 : SchemesCurvesNs120) (h_step_hyp_20206 : SchemesCurvesNs508)
    (h_step_hyp_894 : CoreArithmeticNs2554.LogAbsStruct2) {G₀ : ℕ → ℕ} (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀) {G : ℕ → ℕ}
    (h : IsSchemesCurvesEqPred322 G) : IdealStruct86 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := witt_subspace_exists_lem_6 hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894 h_step_hyp_24266 h k V K A p
    Y W c hK hA hYW ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_le_hyp_776⟩ := hg {G g}
  refine ⟨Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 ideal_mem_lem_64 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 h_le_hyp_15380 r ↦ ?_⟩
  obtain ⟨C, hC⟩ := h_le_hyp_776 h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 ideal_mem_lem_64 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 h_le_hyp_15380
  refine ⟨((Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d) : ℕ) + max C 0,
    fun F _ _ _ hr P hP T j ↦ ?_⟩
  set M : ℕ := (Finset.range (finrank ℚ k * r + 1)).sup fun d ↦ G (g + d)
  set L : ℝ := Real.log |(discr F : ℝ)|
  have h_eq_hyp_4166 : finrank ℚ F ≤ finrank ℚ k * r := by
    rw [← Module.finrank_mul_finrank ℚ k F]
    exact Nat.mul_le_mul_left _ hr
  have h_finrank_le_hyp_18 : (G (g + finrank ℚ F) : ℝ) ≤ M := by
    exact_mod_cast Finset.le_sup (f := fun d ↦ G (g + d)) (Finset.mem_range.2 (Nat.lt_succ_of_le h_eq_hyp_4166))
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

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs2308

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554

theorem core_arithmetic_eq_lem_1186 : CoreArithmeticNs2308 :=
  fun hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894 _ h_step_hyp_24266 _ ↦
    ⟨CoreArithmeticNs2308.core_arithmetic_prop_lem_2720 hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894 h_step_hyp_24266,
      CoreArithmeticNs2308.core_arithmetic_prop_lem_2668 hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894
        h_step_hyp_24266⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
