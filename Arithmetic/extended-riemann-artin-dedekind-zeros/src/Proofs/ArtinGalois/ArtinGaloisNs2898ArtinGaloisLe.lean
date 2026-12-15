module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs720CardLe50

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.ArtinGaloisNs2898
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_1068 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 X →
      norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) ≤ E.Z ^ 2 := by
  obtain ⟨cG, hG⟩ := artin_galois_le_lem_3208 (L := L)
  refine ⟨cG + 2, ?_⟩
  intro E hE m q _ a X hF hX
  have norm_le_lem_26 : 2 ≤ E.matrixDef_284 := le_trans (by omega) hE.1
  have core_arithmetic_prop_lem_2528 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m a := ⟨hF.1, hF.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, hF.2.2.2.1⟩
  have h1 := ArtinDedekindLSeries.ArtinGaloisNs36.abs_le_lem_436 E.ℛ (by omega) norm_le_lem_26 core_arithmetic_prop_lem_2528 core_arithmetic_prop_lem_2528 hF.2.2.2.2 hX
  rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_266] at h1
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_ideal_eq_hyp_18 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 norm_le_lem_26
    have hpos : 0 < E.sc.T ^ E.matrixDef_284 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ E.matrixDef_284 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := hG E (SchemesCurvesNs564.ConvexMeasureSitesNs2.mono (by omega) hE) m a hF.2.2.2.1 hF.2.2.1
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_le_hyp_14548 : (1 : ℝ) ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have h_step_hyp_1252 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z :=
    mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 (pow_nonneg (by linarith) 3)
  have hsq : norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 a q X) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by
    have h4 : (E.Z ^ 2) ^ 2 = E.Z ^ 3 * E.Z := by ring
    rw [h4]
    nlinarith
  exact (pow_le_pow_iff_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) (by positivity) two_ne_zero).1 hsq

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs720.ArtinGaloisNs2898

end
