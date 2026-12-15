module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart20

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L] {χ ψ : L → ℝ} {x y : FilteredRingGrading L}

def IsIntegrableIntegralLePred (χ : L → ℝ) (x : FilteredRingGrading L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integral_eq_zero_of_integrable_lem (int : Integrable (IsIntegrableIntegralLePred χ x)) : integralDef_30 χ x = ∫ a, IsIntegrableIntegralLePred χ x a :=
  integral_le_of_integrable_lem_6 int

theorem convex_measure_eq_zero_lem_100 (h₀ : χ ⊥ = 0) : integralDef_30 χ (0 : FilteredRingGrading L) = 0 := by rw [← convex_measure_eq_zero_lem_478, convex_measure_le_lem_1768 h₀, h₀]

theorem measurable_integral_iff_lem (c : ℝ) (χ : L → ℝ) (x : FilteredRingGrading L) : integralDef_30 (fun S => c * χ S) x = c * integralDef_30 χ x := by
  simp only [integralDef_30, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_eq_of_measurable_lem_10 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (schemes_curves_eq_lem_248 : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  classical
  rw [← integral_indicator hs, ← integral_indicator hs, ← smul_eq_mul, ← abs_of_pos ht,
    ← Measure.integral_comp_div, abs_of_pos ht]
  exact integral_congr_ae (.of_forall fun a => by simp only [indicator_apply, schemes_curves_eq_lem_248])

theorem abs_lt_lem_48 (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : FilteredRingGrading L) : integralDef_30 χ (t • x) = t * integralDef_30 χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_zero_lem_100 h₀, NNReal.coe_zero, zero_mul]
  have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
  simp only [integralDef_30, convex_measure_eq_lem_7182 ht, mul_add]
  rw [integral_eq_of_measurable_lem_10 measurableSet_Ioi pos (fun a => by simp [div_pos_iff_of_pos_right pos])
      fun a => χ (x.step a),
    integral_eq_of_measurable_lem_10 measurableSet_Iic pos (fun a => by simp [div_le_iff₀ pos]) fun a => χ (x.step a) - χ ⊤]

theorem integral_eq_lem_356 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : FilteredRingGrading L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [convex_measure_ne_zero_lem_168, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := by simpa
  have := lintegral_map_equiv (μ := volume) (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
  rw [MeasurableEquiv.coe_mulRight₀, Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv,
    abs_of_nonneg t.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul] at this
  simp only [convex_measure_eq_lem_7182 ht, div_eq_mul_inv, this]

theorem convex_measure_le_of_integrable_lem_4 {C : ℝ} (hC : 0 ≤ C) (IsSumZmodLePred8 : ∀ S T, χ S - χ T ≤ C * convexMeasureDef_34 S T)
    (hx : Integrable (IsIntegrableIntegralLePred χ x)) (hy : Integrable (IsIntegrableIntegralLePred χ y)) :
    integralDef_30 χ x - integralDef_30 χ y ≤ C * √(mass_2 L) * dist x y := by
  rw [integral_eq_zero_of_integrable_lem hx, integral_eq_zero_of_integrable_lem hy, ← integral_sub hx hy, mul_assoc]
  refine (integral_mono (hx.sub hy) ((integrable_integral_le_lem_10 x y).1.const_mul C) fun a => ?_).trans ?_
  · simpa only [Pi.sub_apply, IsIntegrableIntegralLePred, sub_sub_sub_cancel_right] using IsSumZmodLePred8 _ _
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integrable_integral_le_lem_10 x y).2 hC

theorem _root_.PlacedTensorLiouville.ConvexMeasureNs2062.convex_measure_le_of_abs_lem_26 {C : ℝ} (convex_measure_eq_lem_368 : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T))
    (S T : L) : χ S - χ T ≤ C * convexMeasureDef_34 S T := by
  have h₁ := (abs_le.1 (convex_measure_eq_lem_368 S (S ⊓ T) inf_le_left)).2
  have h₂ := (abs_le.1 (convex_measure_eq_lem_368 T (S ⊓ T) inf_le_right)).1
  rw [core_arithmetic_eq_lem_2424]
  linarith

theorem integrable_prop_of_measurable_lem {lo hi : ℝ → ℝ} (measurable_exp_eq_of_cont_lem_2 : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (IsIntegrableIntegralLePred χ x) :=
  integrable_of_le_of_le (measurable_exp_eq_of_cont_lem_2.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => sub_le_sub_right (le a).1 _)
    (.of_forall fun a => sub_le_sub_right (le a).2 _) hlo hhi

theorem abs_lt_lem_546 (A : ℝ≥0) (x : FilteredRingGrading L) : x.convex_measure_le_lem_8 A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [convex_measure_le_lem_2954, convex_measure_eq_lem_2732, convex_measure_ne_zero_lem_168]
    split_ifs <;> first | exact le_top | exact inf_le_left | exact inf_le_right | linarith [A.coe_nonneg]
  · rw [convex_measure_le_lem_2954, convex_measure_eq_lem_372, convex_measure_ne_zero_lem_168]
    split_ifs <;> first | exact bot_le | exact le_sup_left | exact le_sup_right | linarith [A.coe_nonneg]

end FilteredRingGrading
end PlacedTensorLiouville
