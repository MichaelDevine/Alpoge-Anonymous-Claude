import Proofs.SchemesCurves.CoreArithmeticNs1558ArtinGalois40
import Proofs.CoreArithmetic.CoreArithmeticNs2308CoreArithmetic2066
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

noncomputable section
namespace Arithmetic2.CoreArithmeticNs1558
open NumberField Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.CoreArithmeticNs2554 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

namespace CoreArithmeticNs2886

theorem core_arithmetic_prop_lem_1362 (hL : WittSubspaceNs188) (h_le_hyp_8720 : CompleteVarieties.PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338) (h_step_hyp_15350 : AbelianHeightsStruct226)
    (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262) (h_step_hyp_36902 : CompleteVarieties.LogAbsStruct2)
    (h_step_hyp_30178 : SchemesCurvesNs120) (h_step_hyp_20206 : SchemesCurvesNs508) (h_step_hyp_894 : CoreArithmeticNs2554.LogAbsStruct2) {G₀ : ℕ → ℕ} {E : ℕ → ℕ → ℕ}
    (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀)
    (hE : CoreArithmeticNs2792 (fun g n _ => E g n) fun g n d L => E g n * (d * (1 + Real.log d) ^ E g n + L)) :
    IdealStruct46 := by
  intro k _ _ V K A p Y W c hK hA hYW ε hε
  obtain ⟨g, hg⟩ := CoreArithmeticNs2308.witt_subspace_exists_lem_6 hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894 h_step_hyp_24266
    (e := fun g _ => E g g) (err := fun g d L => E g g * (d * (1 + Real.log d) ^ E g g + L)) (fun g => hE g g)
    k V K A p Y W c hK hA hYW ε hε
  beta_reduce at hg
  generalize E g g = B at hg
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_le_hyp_776⟩ := hg {B}
  refine ⟨B, Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 ideal_mem_lem_64 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 h_le_hyp_15380 => ?_⟩
  obtain ⟨C, hC⟩ := h_le_hyp_776 h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 ideal_mem_lem_64 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 h_le_hyp_15380
  refine ⟨B * finrank ℚ k + max C 0, fun F _ _ _ P hP T j =>
    (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ B :=
    one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have h_le_hyp_4022 := div_nonneg (discr_abs_le_lem_22 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ B = u at hu ⊢
  have he : (B : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      B * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have prop_fld_2190 := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu h_le_hyp_4022))
  rw [he, add_mul]
  linarith

end CoreArithmeticNs2886

theorem core_arithmetic_eq_lem_4120 : CoreArithmeticNs2886 :=
  fun hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894 _ h_step_hyp_24266 h =>
    CoreArithmeticNs2886.core_arithmetic_prop_lem_1362 hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_20206 h_step_hyp_894 (E := schemesCurvesDef_308) h_step_hyp_24266 h

end Arithmetic2.CoreArithmeticNs1558
