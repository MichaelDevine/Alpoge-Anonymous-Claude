module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesIntegral42
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCombinatoricsGraph596
public import Proofs.CoreArithmetic.ConvexMeasureNs2208CardNormSum
public import Proofs.ConvexMeasure.ConvexMeasureNs2208AbsNe50

@[expose] public section

namespace ArtinDedekindLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem ConvexMeasureNs50.integrable_exists_of_norm_sum_lem (D : ConvexMeasureNs50 sh) (h0 : ∑ σ : G, D.matrixLinearDef_20 0 σ = 0) {γ : ℝ}
    (hγ : ¬ IsSumLePred104 (D.matrixLinearDef_20 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C T1 : ℝ, ∀ T u0 : ℝ, T1 ≤ T → 1 ≤ u0 →
      u0 ≤ T →
      (∀ τ, IntervalIntegrable (target γ ψ u0 T τ) volume 0 T) ∧
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.sumIntegralDef_8 T δ (target γ ψ u0 T) ≤ -(κ * logDef_12 u0 T ^ 2) + C * (logDef_12 u0 T + u0)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.normAbsSumDef T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logDef_12 u0 T ^ 2) := by
  obtain ⟨ψ, hψ, h_ne_zero_hyp_520, h_le_hyp_5262, C0, h_step_hyp_13806⟩ := ConvexMeasureNs2208.sum_le_of_norm_lem D h0 hγ
  obtain ⟨C1, h_eq_hyp_2366, val_fld_5610⟩ := ConvexMeasureNs2208.sum_exists_of_norm_lem D γ hψ
  refine ⟨ψ, hψ, Real.pi * h_ne_zero_hyp_520, mul_pos Real.pi_pos h_le_hyp_5262, |Real.pi * C0| + C1, 1,
    fun T u0 _ hu0 h_le_hyp_3742 => ?_⟩
  have h_ne_zero_hyp_1544 : 0 < u0 := by linarith
  have val_fld_2864 : 0 ≤ T := by linarith
  obtain ⟨IsConvexMeasureExistsPred82, hS⟩ := val_fld_5610 T u0 hu0 h_le_hyp_3742
  have hB0 : 0 ≤ logDef_12 u0 T :=
    (Real.log_nonneg one_le_two).trans (ConvexMeasureNs2208.log_le_lem_1146 hu0 h_le_hyp_3742)
  refine ⟨fun τ => ?_, ?_, fun δ hδ hδ1 => ?_⟩
  · have hc : ContinuousOn (fun u : ℝ => u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re))
        (Set.uIcc 0 T) := by
      refine ContinuousOn.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => ?_) (Continuous.continuousOn (by fun_prop))
      rw [Set.uIcc_of_le val_fld_2864] at hu
      exact (show 0 < u0 + u by linarith [hu.1]).ne'
    refine (hc.congr fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le val_fld_2864] at hu
    simp only [target, if_pos (And.intro hu.1 hu.2)]
  · obtain ⟨δ0, prop_fld_1244, hδ⟩ := IsConvexMeasureExistsPred82
    refine ⟨δ0, prop_fld_1244, fun δ h1 h2 => (hδ δ h1 h2).trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left (h_step_hyp_13806 u0 T h_ne_zero_hyp_1544 val_fld_2864) Real.pi_pos.le
    have f1 : Real.pi * C0 * (logDef_12 u0 T + 1) ≤ |Real.pi * C0| * (logDef_12 u0 T + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have f2 : (|Real.pi * C0| + C1) * (logDef_12 u0 T + 1) ≤
        (|Real.pi * C0| + C1) * (logDef_12 u0 T + u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : Real.pi * (-(h_ne_zero_hyp_520 * logDef_12 u0 T ^ 2) + C0 * (logDef_12 u0 T + 1)) =
        -(Real.pi * h_ne_zero_hyp_520 * logDef_12 u0 T ^ 2) + Real.pi * C0 * (logDef_12 u0 T + 1) := by ring
    have e2 : (|Real.pi * C0| + C1) * (logDef_12 u0 T + 1) =
        |Real.pi * C0| * (logDef_12 u0 T + 1) + C1 * (logDef_12 u0 T + 1) := by ring
    linarith
  · refine (hS δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)

end ArtinDedekindLSeries
