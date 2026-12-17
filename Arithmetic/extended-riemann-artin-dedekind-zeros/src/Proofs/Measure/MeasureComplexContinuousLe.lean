module

public import Proofs.Measure.MeasurableMeasureIntegral70
public import Proofs.Finrank.FinrankSubgroupComplex
public import Proofs.Norm.ComplexNormFinsetLe4
public import Proofs.Measure.MeasurableMeasureIntegralLt4

@[expose] public section

namespace aux_sym_10207

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem AuxNs208.measure_complex_le_of_sum_lem (D : AuxNs208 sh) (h0 : ∑ σ : G, D.aux_sym_153 0 σ = 0) {γ : ℝ}
    (hγ : ¬ complexSumDef_73 (D.aux_sym_153 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C T1 : ℝ, ∀ T u0 : ℝ, T1 ≤ T → 1 ≤ u0 →
      u0 ≤ T →
      (∀ τ, IntervalIntegrable (target γ ψ u0 T τ) volume 0 T) ∧
      (∃ δ0 : ℝ, 0 < δ0 ∧ ∀ δ, 0 < δ → δ ≤ δ0 →
        D.integralSumDef_2 T δ (target γ ψ u0 T) ≤ -(κ * logDef_16 u0 T ^ 2) + C * (logDef_16 u0 T + u0)) ∧
      ∀ δ, 0 < δ → δ ≤ 1 →
        D.integralNormEnnrealDef T δ (target γ ψ u0 T) ≤ ENNReal.ofReal (C * logDef_16 u0 T ^ 2) := by
  obtain ⟨ψ, hψ, h_step_15108, h_step_18868, C0, h_step_12170⟩ := AuxNs6808.complex_norm_le_lem_64 D h0 hγ
  obtain ⟨C1, h_step_13491, aux_sym_9197⟩ := AuxNs6808.ennreal_finset_le_of_complex_lem D γ hψ
  refine ⟨ψ, hψ, Real.pi * h_step_15108, mul_pos Real.pi_pos h_step_18868, |Real.pi * C0| + C1, 1,
    fun T u0 _ hu0 h_step_13578 => ?_⟩
  have h_step_42436 : 0 < u0 := by linarith
  have aux_sym_4786 : 0 ≤ T := by linarith
  obtain ⟨aux_sym_5944, hS⟩ := aux_sym_9197 T u0 hu0 h_step_13578
  have hB0 : 0 ≤ logDef_16 u0 T :=
    (Real.log_nonneg one_le_two).trans (AuxNs6808.log_le_lem_619 hu0 h_step_13578)
  refine ⟨fun τ => ?_, ?_, fun δ hδ hδ1 => ?_⟩
  · have hc : ContinuousOn (fun u : ℝ => u0 / (u0 + u) * (1 + (ψ τ * cexp (γ * u * I)).re))
        (Set.uIcc 0 T) := by
      refine ContinuousOn.mul (continuousOn_const.div (continuousOn_const.add continuousOn_id)
        fun u hu => ?_) (Continuous.continuousOn (by fun_prop))
      rw [Set.uIcc_of_le aux_sym_4786] at hu
      exact (show 0 < u0 + u by linarith [hu.1]).ne'
    refine (hc.congr fun u hu => ?_).intervalIntegrable
    rw [Set.uIcc_of_le aux_sym_4786] at hu
    simp only [target, if_pos (And.intro hu.1 hu.2)]
  · obtain ⟨δ0, aux_sym_6035, hδ⟩ := aux_sym_5944
    refine ⟨δ0, aux_sym_6035, fun δ h1 h2 => (hδ δ h1 h2).trans ?_⟩
    have hp := mul_le_mul_of_nonneg_left (h_step_12170 u0 T h_step_42436 aux_sym_4786) Real.pi_pos.le
    have f1 : Real.pi * C0 * (logDef_16 u0 T + 1) ≤ |Real.pi * C0| * (logDef_16 u0 T + 1) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have f2 : (|Real.pi * C0| + C1) * (logDef_16 u0 T + 1) ≤
        (|Real.pi * C0| + C1) * (logDef_16 u0 T + u0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : Real.pi * (-(h_step_15108 * logDef_16 u0 T ^ 2) + C0 * (logDef_16 u0 T + 1)) =
        -(Real.pi * h_step_15108 * logDef_16 u0 T ^ 2) + Real.pi * C0 * (logDef_16 u0 T + 1) := by ring
    have e2 : (|Real.pi * C0| + C1) * (logDef_16 u0 T + 1) =
        |Real.pi * C0| * (logDef_16 u0 T + 1) + C1 * (logDef_16 u0 T + 1) := by ring
    linarith
  · refine (hS δ hδ hδ1).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (sq_nonneg _)

end aux_sym_10207
