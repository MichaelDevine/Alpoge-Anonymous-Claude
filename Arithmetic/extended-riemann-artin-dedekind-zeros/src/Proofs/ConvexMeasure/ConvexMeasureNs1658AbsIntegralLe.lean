module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

namespace ArtinDedekindLSeries.ConvexMeasureNs1658

theorem abs_integral_le_of_measurable_lem_2 {T h : ℝ} (hh : 0 < h) (h_mem_hyp_2814 : h ≤ T) {F : ℝ → ℝ}
    (hm : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T)) :
    ∫ v in h..T, |F v - F (v - h)| ≤ h * (eVariationOn F (Set.Icc 0 T)).toReal := by
  set s := Set.Icc (0 : ℝ) T with hs
  have hT : 0 ≤ T := hh.le.trans h_mem_hyp_2814
  have hl : LocallyBoundedVariationOn F s := hbv.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hT⟩
  have h_step_hyp_8682 : h ∈ s := ⟨hh.le, h_mem_hyp_2814⟩
  have hTs : T ∈ s := ⟨hT, le_rfl⟩
  have h_eq_hyp_1070 : T - h ∈ s := ⟨by linarith, by linarith⟩
  set V : ℝ → ℝ := variationOnFromTo F s 0 with hV
  have h_le_hyp_4310 : MonotoneOn V s := variationOnFromTo.monotoneOn hl h0
  have h_mem_hyp_1980 : ∀ a b, a ∈ s → b ∈ s → IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b ha hb => (h_le_hyp_4310.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h_integrable_hyp_100 : IntervalIntegrable (fun v => V (v - h)) MeasureTheory.volume h T := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le h_mem_hyp_2814] at hx hy
    exact h_le_hyp_4310 ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have matrix_linear_exists_lem_288 : ∀ v ∈ Set.Icc h T, |F v - F (v - h)| ≤ V v - V (v - h) := fun v core_arithmetic_eq_lem_15176 =>
    variationOnFromTo.abs_sub_le_sub_of_le hl h0 ⟨by linarith [core_arithmetic_eq_lem_15176.1], by linarith [core_arithmetic_eq_lem_15176.2]⟩
      ⟨by linarith [core_arithmetic_eq_lem_15176.1], core_arithmetic_eq_lem_15176.2⟩ (by linarith)
  have hD : IntervalIntegrable (fun v => V v - V (v - h)) MeasureTheory.volume h T :=
    (h_mem_hyp_1980 h T h_step_hyp_8682 hTs).sub h_integrable_hyp_100
  have h_step_hyp_20352 : IntervalIntegrable (fun v => |F v - F (v - h)|) MeasureTheory.volume h T := by
    refine hD.mono_fun (by fun_prop : Measurable fun v => |F v - F (v - h)|).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le h_mem_hyp_2814]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun v core_arithmetic_eq_lem_15176 => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (matrix_linear_exists_lem_288 v ⟨core_arithmetic_eq_lem_15176.1.le, core_arithmetic_eq_lem_15176.2⟩).trans (le_abs_self _)
  have hshift : ∫ v in h..T, V (v - h) = ∫ v in (0 : ℝ)..(T - h), V v := by
    have e := intervalIntegral.integral_comp_sub_right (f := V) (a := h) (b := T) h
    simpa only [sub_self] using e
  have e1 := intervalIntegral.integral_add_adjacent_intervals (h_mem_hyp_1980 0 h h0 h_step_hyp_8682) (h_mem_hyp_1980 h T h_step_hyp_8682 hTs)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (h_mem_hyp_1980 0 (T - h) h0 h_eq_hyp_1070)
    (h_mem_hyp_1980 (T - h) T h_eq_hyp_1070 hTs)
  have mvpoly_poly_ideal_exists_lem_42 : ∫ v in (T - h)..T, V v ≤ h * V T := by
    have hc := intervalIntegral.integral_mono_on (by linarith) (h_mem_hyp_1980 (T - h) T h_eq_hyp_1070 hTs)
      (intervalIntegrable_const (c := V T)) (fun x hx => h_le_hyp_4310 ⟨by linarith [hx.1], hx.2⟩ hTs hx.2)
    simpa using hc
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : 0 ≤ ∫ v in (0 : ℝ)..h, V v :=
    intervalIntegral.integral_nonneg hh.le (fun x hx => variationOnFromTo.nonneg_of_le F s hx.1)
  have h_mem_hyp_3372 : V T = (eVariationOn F s).toReal := by
    rw [hV, variationOnFromTo.eq_of_le F s hT, hs, Set.inter_self]
  have h_eq_hyp_1326 := intervalIntegral.integral_mono_on h_mem_hyp_2814 h_step_hyp_20352 hD matrix_linear_exists_lem_288
  rw [intervalIntegral.integral_sub (h_mem_hyp_1980 h T h_step_hyp_8682 hTs) h_integrable_hyp_100, hshift] at h_eq_hyp_1326
  rw [← h_mem_hyp_3372]
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1658
