module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

private def core_arithmetic_prop_lem_2 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem abs_le_lem_1736 (s : ℝ) : core_arithmetic_prop_lem_2 s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [core_arithmetic_prop_lem_2, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_abs_le_lem_2 (s a : ℝ) : |core_arithmetic_prop_lem_2 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [core_arithmetic_prop_lem_2, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_integral_eq_lem_4 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integrable_integral_eq_lem_30 (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_integral_eq_lem_10 (s : ℝ) : Integrable (core_arithmetic_prop_lem_2 s) := by
  rw [abs_le_lem_1736]; exact (integrable_integral_eq_lem_4 _ _).sub (integrable_integral_eq_lem_4 _ _)

private theorem abs_integral_eq_lem_2 (s : ℝ) : ∫ a, core_arithmetic_prop_lem_2 s a = s := by
  rw [abs_le_lem_1736, integral_sub (integrable_integral_eq_lem_4 _ _) (integrable_integral_eq_lem_4 _ _), integrable_integral_eq_lem_30, integrable_integral_eq_lem_30, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integrable_abs_integral_eq_lem_2 (s : ℝ) : ∫ a, |core_arithmetic_prop_lem_2 s a| = |s| := by
  simp only [integrable_abs_le_lem_2]
  rw [integral_add (integrable_integral_eq_lem_4 _ _) (integrable_integral_eq_lem_4 _ _), integrable_integral_eq_lem_30, integrable_integral_eq_lem_30, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_eq_lem_56 (x y : FilteredRingGrading L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => core_arithmetic_prop_lem_2 q.1.1 q.2 * q.1.2) ((complex_analytic_eq_lem_698 x y).prod volume) := by
  have measurable_exp_eq_of_cont_lem_2 : Measurable fun q : (ℝ × ℝ) × ℝ => core_arithmetic_prop_lem_2 q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff measurable_exp_eq_of_cont_lem_2.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_integral_eq_lem_10 p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integrable_abs_integral_eq_lem_2]
  simpa only [abs_mul] using (integrable_eq_lem_28 x y).abs

private theorem integral_le_lem_52 (x y : FilteredRingGrading L) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (x.step a)) y - (if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) = ∫ p, core_arithmetic_prop_lem_2 p.1 a * p.2 ∂complex_analytic_eq_lem_698 x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (complex_analytic_eq_lem_698 x y) :=
    ((integrable_eq_lem_126 x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [integral_le_lem_42, integrable_integral_eq_lem_28 x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_eq_lem_126 x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [core_arithmetic_prop_lem_2, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [core_arithmetic_prop_lem_2, h])

theorem integrable_le_lem_10 (x y : FilteredRingGrading L) :
    Integrable fun a => tensorLiouvilleDef_126 (propIndicator (x.step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0 := by
  simp only [integral_le_lem_52]
  exact (integrable_eq_lem_56 x y).integral_prod_right

theorem integrable_integral_le_lem_6 (x y : FilteredRingGrading L) : tensorLiouvilleDef_126 x y = ∫ a, (tensorLiouvilleDef_126 (propIndicator (x.step a)) y - if a ≤ 0 then y.integrable_integral_eq_of_tendsto_lem else 0) := by
  simp only [integral_le_lem_52]
  rw [← integral_integral_swap (integrable_eq_lem_56 x y), integral_eq_lem_164]
  simp only [integral_mul_const, abs_integral_eq_lem_2]

theorem integrable_le_lem_4 (S : L) (x : FilteredRingGrading L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, inf_comm S] using integrable_le_lem_10 x (propIndicator S)

theorem integral_le_lem_134 (S : L) (x : FilteredRingGrading L) :
    tensorLiouvilleDef_126 (propIndicator S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [convex_measure_eq_lem_1918, convex_measure_eq_lem_3758, inf_comm S, convex_measure_eq_lem_500 x] using integrable_integral_le_lem_6 x (propIndicator S)

theorem tendsto_lt_lem_4 (S T : L) : dist (propIndicator S) (propIndicator T) ^ 2 = ConvexMeasureNs2062.convexMeasureDef_34 S T := by
  rw [abs_le_lem_16, integral_eq_lem_300, integral_eq_lem_300, convex_measure_eq_lem_1918, ConvexMeasureNs2062.core_arithmetic_eq_lem_2424]

theorem tendsto_lt_lem_12 (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.schemes_curves_eq_lem_2) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← convex_measure_eq_lem_1800, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_lt_lem_8 (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => propIndicator (x.step b)) (𝓝[<] a) (𝓝 (propIndicator (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_lt_lem_12 x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← ConvexMeasureNs2062.convex_measure_eq_lem_1834 (x.anti (le_of_lt hb)), ConvexMeasureNs2062.convex_measure_le_lem_2826, ← tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]

theorem tendsto_lt_lem_10 (x y : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => tensorLiouvilleDef_126 (propIndicator (x.step b)) y) (𝓝[<] a) (𝓝 (tensorLiouvilleDef_126 (propIndicator (x.step a)) y)) :=
  ((cont_eq_lem_206.comp (Continuous.prodMk_left y)).tendsto _).comp (tendsto_lt_lem_8 x a)

theorem tendsto_lt_lem_2 (S : L) (x : FilteredRingGrading L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [convex_measure_eq_lem_1918, inf_comm S] using tendsto_lt_lem_10 x (propIndicator S) a

theorem convex_measure_le_of_tendsto_lem_30 {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem convex_measure_eq_of_tendsto_lem_6 {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (convex_measure_le_of_tendsto_lem_30 (ae.mono fun _ h _ => h.le) hf hg) (convex_measure_le_of_tendsto_lem_30 (ae.mono fun _ h _ => h.ge) hg hf)

theorem convex_measure_eq_of_integrable_integral_lem_10 {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem integral_le_of_integrable_lem_6 {deg : L → ℝ} {x : FilteredRingGrading L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    integralDef_30 deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, integralDef_30]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem convex_measure_eq_lem_2104 (x : FilteredRingGrading L) : tensorLiouvilleDef_126 (propIndicator ⊤) x = x.integrable_integral_eq_of_tendsto_lem := by rw [abs_eq_zero_lem_96, convex_measure_eq_lem_1096, one_mul]

theorem convex_measure_lt_lem_368 (z x : FilteredRingGrading L) : tensorLiouvilleDef_126 z x = integralDef_30 (fun S => tensorLiouvilleDef_126 (propIndicator S) x) z := by
  rw [integral_le_of_integrable_lem_6] <;> simp only [convex_measure_eq_lem_2104]
  exacts [integrable_integral_le_lem_6 z x, integrable_le_lem_10 z x]

end PlacedTensorLiouville.FilteredRingGrading.ConvexMeasureNs186
