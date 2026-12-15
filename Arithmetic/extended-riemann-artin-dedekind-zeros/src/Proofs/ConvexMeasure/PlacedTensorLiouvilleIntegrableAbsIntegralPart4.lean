module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixMatrixExistsPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleExpIntegralLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part3

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace PlacedTensorLiouville

private theorem integrable_abs_integral_eq_lem (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  ((memLp_id_gaussianReal 1).integrable (by simp)).const_mul d

private theorem integrable_integral_eq_lem_12 (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((integrable_abs_integral_eq_lem d).sub (integrable_const ϑ)).pos_part

theorem tendsto_eq_lem_250 {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : integralDef_20 d (d * ϑ) = d * integralDef_20 1 ϑ := by
  simp only [integralDef_20, ← integral_const_mul, mul_max_of_nonneg _ _ hd, mul_zero, mul_sub,
    one_mul]

theorem integral_eq_lem_220 {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), integralDef_20 d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), integralDef_20 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [zero_pow two_ne_zero, zero_mul]
    refine (setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_).trans (integral_zero ℝ ℝ)
    simp [integralDef_20, (mem_Ioi.1 hr).le]
  · have h := congrArg (d * ·) (integral_comp_mul_left_Ioi (integralDef_20 d) 0 hd)
    simp only [mul_zero, tendsto_eq_lem_250 hd.le, integral_const_mul, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hd.ne', one_mul] at h
    rw [← h]
    ring

theorem tendsto_eq_lem_584 (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => integralDef_20 (ξ * d) (ξ * β - φ) - integralDef_20 (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * IsAbsLePred54 d β)) := by
  have hs : MeasurableSet {z : ℝ | β ≤ d * z} :=
    measurableSet_le measurable_const (measurable_id.const_mul d)
  rw [show φ * IsAbsLePred54 d β = ∫ z, {z | β ≤ d * z}.indicator (fun _ => φ) z ∂gaussianReal 0 1 by
    rw [integral_indicator_const _ hs, smul_eq_mul, mul_comm]; rfl]
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun ξ z => max (ξ * d * z - (ξ * β - φ)) 0 - max (ξ * d * z - ξ * β) 0) (fun _ => φ)
    (.of_forall fun ξ => ((integrable_integral_eq_lem_12 _ _).sub (integrable_integral_eq_lem_12 _ _)).aestronglyMeasurable)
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
  · simp only [integralDef_20]
    exact integral_sub (integrable_integral_eq_lem_12 _ _) (integrable_integral_eq_lem_12 _ _)

theorem integrable_le_lem_8 (β : ℝ) : IsAbsLePred54 0 β = if β ≤ 0 then 1 else 0 := by
  by_cases h : β ≤ 0 <;> simp [IsAbsLePred54, h]

theorem integrable_integral_eq_zero_lem (d : ℝ) : Integrable fun b => IsAbsLePred54 d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_abs_le_of_measurable_lem (X := fun z => d * z) (measurable_id.const_mul d) (integrable_abs_integral_eq_lem d)

theorem integral_eq_zero_lem_32 (d : ℝ) : ∫ b, (IsAbsLePred54 d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (abs_integral_le_of_integrable_measurable_lem (X := fun z => d * z) (measurable_id.const_mul d)
    (integrable_abs_integral_eq_lem d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end PlacedTensorLiouville
