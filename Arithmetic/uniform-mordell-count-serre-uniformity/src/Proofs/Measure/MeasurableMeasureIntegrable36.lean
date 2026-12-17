module

public import Proofs.Measure.MeasureIntegralMatrix10
public import Proofs.Measure.MeasureIntegrableIntegralLe12
import Proofs.Measure.MeasurableMeasureIntegrable28

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace aux_sym_4249

private theorem aux_sym_75 (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integrable_lem_37 (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((aux_sym_75 d).sub (integrable_const ϑ)).sup (integrable_const 0)

theorem aux_eq_lem_6884 {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : integralDef_4 d (d * ϑ) = d * integralDef_4 1 ϑ := by
  simp only [integralDef_4, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]

theorem integral_eq_lem_60 {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), integralDef_4 d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), integralDef_4 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [integralDef_4, le_of_lt hr]]
    simp
  · have := integral_comp_mul_left_Ioi (integralDef_4 d) 0 hd
    simp only [aux_eq_lem_6884 hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']

theorem tendsto_nhds_lem_280 (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => integralDef_4 (ξ * d) (ξ * β - φ) - integralDef_4 (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * auxDef_3573 d β)) := by
  have hm : MeasurableSet {z : ℝ | β ≤ d * z} := measurableSet_le measurable_const (by fun_prop)
  simp only [integralDef_4, ← integral_sub (integrable_lem_37 _ _) (integrable_lem_37 _ _)]
  rw [auxDef_3573, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((integrable_lem_37 _ _).sub (integrable_lem_37 _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ * d * z - (ξ * β - φ) - (ξ * d * z - ξ * β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : β ≤ d * z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]

theorem aux_le_lem_5403 (β : ℝ) : auxDef_3573 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [auxDef_3573, h]

theorem integrable_lt_lem_2 (d : ℝ) : Integrable fun b => auxDef_3573 d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_le_of_measurable_lem (by fun_prop) (aux_sym_75 d)

theorem integral_eq_zero_lem_8 (d : ℝ) : ∫ b, (auxDef_3573 d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_le_of_measurable_integrable_lem (by fun_prop) (aux_sym_75 d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end aux_sym_4249
