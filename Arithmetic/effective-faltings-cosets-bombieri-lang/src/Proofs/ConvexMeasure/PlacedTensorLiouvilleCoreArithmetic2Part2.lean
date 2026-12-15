module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMem

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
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

private theorem convex_measure_eq_zero_of_tendsto_lem_6 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ} (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) :
    f a = 0 := by
  refine tendsto_nhds_unique_of_frequently_eq cont tendsto_const_nhds
    ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  by_contra! coeff_ne_zero_of_val_lem
  have := measure_mono_null (s := Ioo l a) (fun b hb => coeff_ne_zero_of_val_lem b hb) ae
  simp [hl.not_ge] at this

theorem convex_measure_eq_lem_6194 {V y z : FilteredRingGrading L} (h : tensorLiouvilleDef_126 V (y ⊞₂ z) = tensorLiouvilleDef_126 V y + tensorLiouvilleDef_126 V z) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (V.step a)) (y ⊞₂ z) = tensorLiouvilleDef_126 (propIndicator (V.step a)) y + tensorLiouvilleDef_126 (propIndicator (V.step a)) z := by
  obtain ⟨tensorLiouvilleDef_52, h_card_eq_hyp_52⟩ : ∃ tensorLiouvilleDef_52 : FilteredRingGrading L → ℝ → ℝ,
      ∀ w b, tensorLiouvilleDef_52 w b = tensorLiouvilleDef_126 (propIndicator (V.step b)) w - if b ≤ 0 then w.integrable_integral_eq_of_tendsto_lem else 0 := ⟨_, fun _ _ => rfl⟩
  have int : ∀ w, Integrable (tensorLiouvilleDef_52 w) := fun w => funext (h_card_eq_hyp_52 w) ▸ integrable_le_lem_10 V w
  have eq : ∀ w, ∫ b, tensorLiouvilleDef_52 w b = tensorLiouvilleDef_126 V w := fun w => by simp only [h_card_eq_hyp_52, ← integrable_integral_le_lem_6]
  have split : ∀ b, tensorLiouvilleDef_52 (y ⊞₂ z) b - (tensorLiouvilleDef_52 y b + tensorLiouvilleDef_52 z b) =
      tensorLiouvilleDef_126 (propIndicator (V.step b)) (y ⊞₂ z) - (tensorLiouvilleDef_126 (propIndicator (V.step b)) y + tensorLiouvilleDef_126 (propIndicator (V.step b)) z) := fun b => by
    simp only [h_card_eq_hyp_52, convex_measure_eq_lem_1062]
    split_ifs <;> ring
  have val_fld_1504 : Integrable fun b => tensorLiouvilleDef_52 y b + tensorLiouvilleDef_52 z b := (int y).add (int z)
  have zero : ∫ b, (tensorLiouvilleDef_52 (y ⊞₂ z) b - (tensorLiouvilleDef_52 y b + tensorLiouvilleDef_52 z b)) = 0 := by
    rw [integral_sub (int _) val_fld_1504, integral_add (int y) (int z), eq, eq, eq, h, sub_self]
  have h_eq_hyp_8130 : Integrable fun b => tensorLiouvilleDef_52 (y ⊞₂ z) b - (tensorLiouvilleDef_52 y b + tensorLiouvilleDef_52 z b) := (int _).sub val_fld_1504
  have ae := (integral_eq_zero_iff_of_nonneg
    (fun b => (sub_nonneg.2 (convex_measure_le_lem_3684 _ y z)).trans_eq (split b).symm) h_eq_hyp_8130).1 zero
  have cont : ∀ w : FilteredRingGrading L, Tendsto (fun b => tensorLiouvilleDef_126 (propIndicator (V.step b)) w) (𝓝[<] a) (𝓝 (tensorLiouvilleDef_126 (propIndicator (V.step a)) w)) :=
    fun w => ((cont_eq_lem_206.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_lt_lem_8 V a)
  simp only [split] at ae
  exact sub_eq_zero.1 (convex_measure_eq_zero_of_tendsto_lem_6 ae ((cont _).sub ((cont y).add (cont z))))

end FilteredRingGrading
end PlacedTensorLiouville
