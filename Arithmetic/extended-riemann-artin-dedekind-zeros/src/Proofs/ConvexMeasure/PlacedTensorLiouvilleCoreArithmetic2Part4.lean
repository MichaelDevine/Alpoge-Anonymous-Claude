module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private def core_arithmetic_prop_lem_2 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem abs_le_lem_1736 (s a : ℝ) :
    core_arithmetic_prop_lem_2 s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |core_arithmetic_prop_lem_2 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [core_arithmetic_prop_lem_2, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem integrable_integral_eq_lem_4 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem abs_integral_eq_lem_2 (s : ℝ) : ∫ a, core_arithmetic_prop_lem_2 s a = s ∧ ∫ a, |core_arithmetic_prop_lem_2 s a| = |s| := by
  simp only [↓(abs_le_lem_1736 _ _).2, (abs_le_lem_1736 _ _).1,
    integral_sub (integrable_integral_eq_lem_4 0 s) (integrable_integral_eq_lem_4 s 0),
    integral_add (integrable_integral_eq_lem_4 0 s) (integrable_integral_eq_lem_4 s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem integrable_eq_lem_56 (x y : FilteredRingGrading L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => core_arithmetic_prop_lem_2 q.1.1 q.2 * q.1.2) ((complex_analytic_eq_lem_698 x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p => ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((integrable_integral_eq_lem_4 0 p.1).sub (integrable_integral_eq_lem_4 p.1 0)).congr
      (.of_forall fun a => (abs_le_lem_1736 _ a).1.symm)).mul_const p.2
  refine (integrable_eq_lem_28 x y).norm.congr (.of_forall fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (abs_integral_eq_lem_2 _).2]

private theorem integral_le_lem_52 (x y : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) y - (if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) = ∫ p, core_arithmetic_prop_lem_2 p.1 a * p.2 ∂complex_analytic_eq_lem_698 x y := by
  have hi : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (complex_analytic_eq_lem_698 x y) :=
    (integrable_eq_lem_126 x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p => by split_ifs <;> simp)
  rw [integral_le_lem_42]
  split_ifs with h
  on_goal 1 => rw [integrable_integral_eq_lem_28 x y, ← integral_sub hi (integrable_eq_lem_126 x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p => by
    simp only [core_arithmetic_prop_lem_2, h, ↓reduceIte]; split_ifs <;> ring)

theorem integrable_le_lem_10 (x y : FilteredRingGrading L) :
    Integrable fun a => tensorLiouvilleDef_126 (propIndicator (x.step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0 :=
  (integrable_eq_lem_56 x y).integral_prod_right.congr (.of_forall fun a => (integral_le_lem_52 x y a).symm)

theorem integrable_integral_le_lem_6 (x y : FilteredRingGrading L) :
    tensorLiouvilleDef_126 x y = ∫ a, (tensorLiouvilleDef_126 (propIndicator (x.step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) := by
  simp only [integral_le_lem_52, integral_eq_lem_164 x y]
  rw [← integral_integral_swap (integrable_eq_lem_56 x y)]
  simp only [integral_mul_const, (abs_integral_eq_lem_2 _).1]

theorem integrable_le_lem_4 (S : L) (x : FilteredRingGrading L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, inf_comm] using integrable_le_lem_10 x (propIndicator S)

theorem integral_le_lem_134 (S : L) (x : FilteredRingGrading L) :
    tensorLiouvilleDef_126 (propIndicator S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, integrable_integral_le_lem_6]
  simp only [convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, inf_comm]

theorem tendsto_lt_lem_4 (S T : L) : dist (propIndicator S) (propIndicator T) ^ 2 = ConvexMeasureNs2062.convexMeasureDef_34 S T := by
  rw [CoreArithmeticNs3666.abs_le_lem_16, integral_eq_lem_300, integral_eq_lem_300, convex_measure_eq_lem_1918, ConvexMeasureNs2062.core_arithmetic_eq_lem_2424]

theorem tendsto_lt_lem_12 (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have cont_mem_lem_26 := CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at cont_mem_lem_26
  refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b (hb : b < a) =>
    hc.trans_le (ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti hb.le)), fun c hc => ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := cont_mem_lem_26.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti hb.1.le)).trans_lt hb₀

theorem tendsto_lt_lem_8 (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => propIndicator (x.step b)) (𝓝[<] a) (𝓝 (propIndicator (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_lt_lem_12 x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  rw [← ConvexMeasureNs2062.convex_measure_eq_lem_1834 (x.anti hb.le), ConvexMeasureNs2062.convex_measure_le_lem_2826, ← tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]

private theorem convex_measure_eq_zero_of_tendsto_lem_6 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null : volume (Ioo b₀ a) = 0 := measure_mono_null (fun b hb => hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

theorem convex_measure_eq_lem_6194 {V y z : FilteredRingGrading L} (h : tensorLiouvilleDef_126 V (y ⊞₂ z) = tensorLiouvilleDef_126 V y + tensorLiouvilleDef_126 V z) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (V.step a)) (y ⊞₂ z) = tensorLiouvilleDef_126 (propIndicator (V.step a)) y + tensorLiouvilleDef_126 (propIndicator (V.step a)) z := by
  have hy := integrable_le_lem_10 V y
  have hz := integrable_le_lem_10 V z
  have hyz := integrable_le_lem_10 V (y ⊞₂ z)
  have e (b : ℝ) : (tensorLiouvilleDef_126 (propIndicator (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).integrable_integral_eq_of_tendsto_lem else 0) -
      ((tensorLiouvilleDef_126 (propIndicator (V.step b)) y - if b ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) +
        (tensorLiouvilleDef_126 (propIndicator (V.step b)) z - if b ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0)) =
      tensorLiouvilleDef_126 (propIndicator (V.step b)) (y ⊞₂ z) - (tensorLiouvilleDef_126 (propIndicator (V.step b)) y + tensorLiouvilleDef_126 (propIndicator (V.step b)) z) := by
    simp only [convex_measure_eq_lem_1062]; split_ifs <;> ring
  refine sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_6 ((integral_eq_zero_iff_of_nonneg
    (fun b => sub_nonneg.2 (CoreArithmeticNs3666.convex_measure_le_lem_3684 _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← integrable_integral_le_lem_6, ← integrable_integral_le_lem_6, ← integrable_integral_le_lem_6, h, sub_self])
  have h_step_hyp_29030 (w : FilteredRingGrading L) :
      Tendsto (fun b => tensorLiouvilleDef_126 (propIndicator (V.step b)) w) (𝓝[<] a) (𝓝 (tensorLiouvilleDef_126 (propIndicator (V.step a)) w)) := by
    simp only [CoreArithmeticNs3666.convex_measure_eq_lem_500 _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b => dist_nonneg)
      (fun b => (Real.dist_eq _ _).trans_le (CoreArithmeticNs3666.abs_le_lem_896 w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (tendsto_lt_lem_8 V a)).const_mul (norm_integral_eq_of_measurable_lem w)
  exact (h_step_hyp_29030 _).sub ((h_step_hyp_29030 y).add (h_step_hyp_29030 z))

end FilteredRingGrading
end PlacedTensorLiouville
