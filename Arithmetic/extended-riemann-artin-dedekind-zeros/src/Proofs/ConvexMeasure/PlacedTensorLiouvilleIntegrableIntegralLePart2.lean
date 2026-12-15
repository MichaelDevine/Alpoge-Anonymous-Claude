module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleChainMeasurableMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L] {χ ψ : L → ℝ} {x y : FilteredRingGrading L}

def IsIntegrableIntegralLePred (χ : L → ℝ) (x : FilteredRingGrading L) (a : ℝ) : ℝ := χ (x.step a) - if a ≤ 0 then χ ⊤ else 0

theorem integral_eq_zero_of_integrable_lem (int : Integrable (IsIntegrableIntegralLePred χ x)) :
    integralDef_30 χ x = ∫ a, IsIntegrableIntegralLePred χ x a :=
  integral_le_of_integrable_lem_6 int

theorem convex_measure_eq_zero_lem_100 (h₀ : χ ⊥ = 0) : integralDef_30 χ (0 : FilteredRingGrading L) = 0 := by
  rw [integralDef_30, setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_,
    setIntegral_eq_zero_of_forall_eq_zero fun a ha => ?_, add_zero]
  · simp [convex_measure_ne_zero_lem_168, mem_Iic.1 ha]
  · simp [convex_measure_ne_zero_lem_168, not_le.2 (mem_Ioi.1 ha), h₀]

theorem measurable_integral_iff_lem (c : ℝ) (χ : L → ℝ) (x : FilteredRingGrading L) :
    integralDef_30 (fun S => c * χ S) x = c * integralDef_30 χ x := by
  simp only [integralDef_30, ← mul_sub, integral_const_mul, mul_add]

private theorem integral_eq_of_measurable_lem_10 {s : Set ℝ} (hs : MeasurableSet s) {t : ℝ} (ht : 0 < t)
    (schemes_curves_eq_lem_248 : ∀ a, a / t ∈ s ↔ a ∈ s) (f : ℝ → ℝ) : ∫ a in s, f (a / t) = t * ∫ a in s, f a := by
  have e : (s.indicator fun a => f (a / t)) = fun a => s.indicator f (a / t) := by
    ext a
    by_cases h : a ∈ s <;> simp [indicator, h, schemes_curves_eq_lem_248]
  rw [← integral_indicator hs, ← integral_indicator hs, e, Measure.integral_comp_div, abs_of_pos ht,
    smul_eq_mul]

theorem abs_lt_lem_48 (h₀ : χ ⊥ = 0) (t : ℝ≥0) (x : FilteredRingGrading L) :
    integralDef_30 χ (t • x) = t * integralDef_30 χ x := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [convex_measure_eq_zero_lem_100 h₀]
  have ht' : (0 : ℝ) < t := by positivity
  simp only [integralDef_30, convex_measure_eq_lem_7182 ht]
  rw [integral_eq_of_measurable_lem_10 measurableSet_Ioi ht'
      (fun a => by simp [lt_div_iff₀ ht']) (fun a => χ (x.step a)),
    integral_eq_of_measurable_lem_10 measurableSet_Iic ht'
      (fun a => by simp [div_le_iff₀ ht']) (fun a => χ (x.step a) - χ ⊤),
    mul_add]

theorem integral_eq_lem_356 {ε : L → ℝ≥0∞} (h₀ : ε ⊥ = 0) (h₁ : ε ⊤ = 0) (t : ℝ≥0) (x : FilteredRingGrading L) :
    ∫⁻ a, ε ((t • x).step a) = t * ∫⁻ a, ε (x.step a) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [convex_measure_ne_zero_lem_168, apply_ite ε, h₀, h₁]
  have ht' : (t : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 ht)
  have e := lintegral_map_equiv (fun a => ε (x.step a)) (MeasurableEquiv.mulRight₀ _ ht')
    (μ := volume)
  rw [show ⇑(MeasurableEquiv.mulRight₀ _ ht') = (· * (t : ℝ)⁻¹) from rfl,
    Real.map_volume_mul_right ht', lintegral_smul_measure, inv_inv] at e
  simpa [convex_measure_eq_lem_7182 ht, div_eq_mul_inv] using e.symm

theorem convex_measure_le_of_integrable_lem_4 {C : ℝ} (hC : 0 ≤ C) (IsSumZmodLePred8 : ∀ S T, χ S - χ T ≤ C * convexMeasureDef_34 S T)
    (hx : Integrable (IsIntegrableIntegralLePred χ x)) (hy : Integrable (IsIntegrableIntegralLePred χ y)) :
    integralDef_30 χ x - integralDef_30 χ y ≤ C * √(mass_2 L) * dist x y := by
  rw [integral_eq_zero_of_integrable_lem hx, integral_eq_zero_of_integrable_lem hy, ← integral_sub hx hy]
  have hd := integrable_integral_le_lem_10 x y
  calc _ ≤ ∫ a, C * convexMeasureDef_34 (x.step a) (y.step a) :=
        integral_mono (hx.sub hy) (hd.1.const_mul C) fun a => by
          simp only [IsIntegrableIntegralLePred, Pi.sub_apply]; linarith [IsSumZmodLePred8 (x.step a) (y.step a)]
    _ ≤ _ := by rw [integral_const_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hd.2 hC

theorem _root_.PlacedTensorLiouville.ConvexMeasureNs2062.convex_measure_le_of_abs_lem_26 {C : ℝ}
    (convex_measure_eq_lem_368 : ∀ S T, T ≤ S → |χ S - χ T| ≤ C * (val S - val T)) (S T : L) :
    χ S - χ T ≤ C * convexMeasureDef_34 S T := by
  have hm : C * _ = C * _ := congrArg (C * ·) (ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 S T)
  rw [convexMeasureDef_34]
  linarith [convex_measure_eq_lem_368 S (S ⊓ T) inf_le_left, convex_measure_eq_lem_368 T (S ⊓ T) inf_le_right,
    le_abs_self (χ S - χ (S ⊓ T)), neg_abs_le (χ T - χ (S ⊓ T))]

theorem integrable_prop_of_measurable_lem {lo hi : ℝ → ℝ} (measurable_exp_eq_of_cont_lem_2 : Measurable fun a => χ (x.step a))
    (hlo : Integrable fun a => lo a - if a ≤ 0 then χ ⊤ else 0)
    (hhi : Integrable fun a => hi a - if a ≤ 0 then χ ⊤ else 0)
    (le : ∀ a, lo a ≤ χ (x.step a) ∧ χ (x.step a) ≤ hi a) : Integrable (IsIntegrableIntegralLePred χ x) := by
  refine integrable_of_le_of_le (measurable_exp_eq_of_cont_lem_2.sub (Measurable.ite measurableSet_Iic measurable_const
    measurable_const)).aestronglyMeasurable (.of_forall fun a => ?_) (.of_forall fun a => ?_)
    hlo hhi
  all_goals simp only [IsIntegrableIntegralLePred]; linarith [le a]

theorem abs_lt_lem_546 (A : ℝ≥0) (x : FilteredRingGrading L) : x.convex_measure_le_lem_8 A ∈ Icc (x ⊓ 0) (x ⊔ 0) := by
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> simp only [convex_measure_eq_lem_2732, convex_measure_eq_lem_372, convex_measure_ne_zero_lem_168, convex_measure_le_lem_2954] <;>
    split_ifs <;> first
      | exact le_top | exact bot_le | exact inf_le_left | exact le_sup_left
      | (exfalso; linarith [A.coe_nonneg]) | simp

end FilteredRingGrading
end PlacedTensorLiouville
