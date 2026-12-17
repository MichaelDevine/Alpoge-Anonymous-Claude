module
public import Proofs.Measure.MeasureIntegralMatrix16
public import Proofs.Measure.MeasureIntegrableIntegralLe57
import Proofs.Measure.MeasurableMeasureIntegrable109

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace aux_sym_4249

private theorem aux_sym_75 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by simp)).const_mul d

private theorem integrable_lem_37 (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((aux_sym_75 d).sub (integrable_const ϑ)).pos_part

theorem aux_eq_lem_6884 {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : integralDef_4 d (d * ϑ) = d * integralDef_4 1 ϑ := by
  simp only [integralDef_4, ← integral_const_mul, mul_max_of_nonneg _ _ hd, mul_zero, mul_sub,
    one_mul]

theorem integral_eq_lem_60 {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), integralDef_4 d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), integralDef_4 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_pow two_ne_zero, zero_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).trans (integral_zero ℝ ℝ)
    simp [integralDef_4, (mem_Ioi.1 hr).le]
  · have h := congrArg (d * ·) (integral_comp_mul_left_Ioi (integralDef_4 d) 0 hd)
    simp only [mul_zero, aux_eq_lem_6884 hd.le, integral_const_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul] at h
    rw [← h]
    ring

theorem tendsto_nhds_lem_280 (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => integralDef_4 (ξ * d) (ξ * β - φ) - integralDef_4 (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * auxDef_3573 d β)) := by
  have hs : MeasurableSet {z : ℝ | β ≤ d * z} :=
    measurableSet_le measurable_const (measurable_id.const_mul d)
  rw [show φ * auxDef_3573 d β = ∫ z, {z | β ≤ d * z}.indicator (fun _ => φ) z ∂gaussianReal 0 1 by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]; rfl]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ z => max (ξ * d * z - (ξ * β - φ)) 0 - max (ξ * d * z - ξ * β) 0) (fun _ => φ)
    (.of_forall fun ξ => ((integrable_lem_37 _ _).sub (integrable_lem_37 _ _)).aestronglyMeasurable)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ)
    (.of_forall fun z => ?_)).congr fun ξ => ?_
  · have := abs_max_sub_max_le_abs (ξ * d * z - (ξ * β - φ)) (ξ * d * z - ξ * β) 0
    rwa [sub_sub_sub_cancel_left, sub_sub_cancel, abs_of_nonneg hφ, ← Real.norm_eq_abs] at this
  · by_cases h : β ≤ d * z
    · rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h)]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun ξ hξ => ?_)
      have : 0 ≤ ξ * (d * z - β) := mul_nonneg hξ (sub_nonneg.2 h)
      dsimp only
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h)]
      have hu : 0 < β - d * z := by linarith [not_le.1 h]
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop (φ / (β - d * z))).mono fun ξ hξ => ?_)
      have h₁ : φ ≤ ξ * (β - d * z) := (div_le_iff₀ hu).1 hξ
      dsimp only
      rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_zero]
  · simp only [integralDef_4]
    exact integral_sub (integrable_lem_37 _ _) (integrable_lem_37 _ _)

theorem aux_le_lem_5403 (β : ℝ) : auxDef_3573 0 β = if β ≤ 0 then 1 else 0 := by
  by_cases h : β ≤ 0 <;> simp [auxDef_3573, h]

theorem integrable_lt_lem_2 (d : ℝ) : Integrable fun b => auxDef_3573 d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_le_of_measurable_lem (X := fun z => d * z) (measurable_id.const_mul d) (aux_sym_75 d)

theorem integral_eq_zero_lem_8 (d : ℝ) : ∫ b, (auxDef_3573 d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_le_of_measurable_integrable_lem (X := fun z => d * z) (measurable_id.const_mul d)
    (aux_sym_75 d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end aux_sym_4249
