module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

namespace aux_sym_10207.MeasurableMeasureNs97

theorem integral_le_of_measurable_lem_3 {T h : ℝ} (hh : 0 < h) (h_step_36435 : h ≤ T) {F : ℝ → ℝ}
    (hm : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T)) :
    ∫ v in h..T, |F v - F (v - h)| ≤ h * (eVariationOn F (Set.Icc 0 T)).toReal := by
  set s := Set.Icc (0 : ℝ) T with hs
  have hT : 0 ≤ T := hh.le.trans h_step_36435
  have hl : LocallyBoundedVariationOn F s := hbv.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hT⟩
  have h_step_7629 : h ∈ s := ⟨hh.le, h_step_36435⟩
  have hTs : T ∈ s := ⟨hT, le_rfl⟩
  have h_step_6216 : T - h ∈ s := ⟨by linarith, by linarith⟩
  set V : ℝ → ℝ := variationOnFromTo F s 0 with hV
  have h_step_15816 : MonotoneOn V s := variationOnFromTo.monotoneOn hl h0
  have h_step_25410 : ∀ a b, a ∈ s → b ∈ s → IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b ha hb => (h_step_15816.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h_step_30413 : IntervalIntegrable (fun v => V (v - h)) MeasureTheory.volume h T := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le h_step_36435] at hx hy
    exact h_step_15816 ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have aux_sym_2202 : ∀ v ∈ Set.Icc h T, |F v - F (v - h)| ≤ V v - V (v - h) := fun v aux_sym_6589 =>
    variationOnFromTo.abs_sub_le_sub_of_le hl h0 ⟨by linarith [aux_sym_6589.1], by linarith [aux_sym_6589.2]⟩
      ⟨by linarith [aux_sym_6589.1], aux_sym_6589.2⟩ (by linarith)
  have hD : IntervalIntegrable (fun v => V v - V (v - h)) MeasureTheory.volume h T :=
    (h_step_25410 h T h_step_7629 hTs).sub h_step_30413
  have h_step_18010 : IntervalIntegrable (fun v => |F v - F (v - h)|) MeasureTheory.volume h T := by
    refine hD.mono_fun (by fun_prop : Measurable fun v => |F v - F (v - h)|).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le h_step_36435]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun v aux_sym_6589 => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (aux_sym_2202 v ⟨aux_sym_6589.1.le, aux_sym_6589.2⟩).trans (le_abs_self _)
  have hshift : ∫ v in h..T, V (v - h) = ∫ v in (0 : ℝ)..(T - h), V v := by
    have e := intervalIntegral.integral_comp_sub_right (f := V) (a := h) (b := T) h
    simpa only [sub_self] using e
  have e1 := intervalIntegral.integral_add_adjacent_intervals (h_step_25410 0 h h0 h_step_7629) (h_step_25410 h T h_step_7629 hTs)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (h_step_25410 0 (T - h) h0 h_step_6216)
    (h_step_25410 (T - h) T h_step_6216 hTs)
  have aux_sym_10764 : ∫ v in (T - h)..T, V v ≤ h * V T := by
    have hc := intervalIntegral.integral_mono_on (by linarith) (h_step_25410 (T - h) T h_step_6216 hTs)
      (intervalIntegrable_const (c := V T)) (fun x hx => h_step_15816 ⟨by linarith [hx.1], hx.2⟩ hTs hx.2)
    simpa using hc
  have aux_sym_8976 : 0 ≤ ∫ v in (0 : ℝ)..h, V v :=
    intervalIntegral.integral_nonneg hh.le (fun x hx => variationOnFromTo.nonneg_of_le F s hx.1)
  have h_step_43910 : V T = (eVariationOn F s).toReal := by
    rw [hV, variationOnFromTo.eq_of_le F s hT, hs, Set.inter_self]
  have h_step_7688 := intervalIntegral.integral_mono_on h_step_36435 h_step_18010 hD aux_sym_2202
  rw [intervalIntegral.integral_sub (h_step_25410 h T h_step_7629 hTs) h_step_30413, hshift] at h_step_7688
  rw [← h_step_43910]
  linarith

end aux_sym_10207.MeasurableMeasureNs97
