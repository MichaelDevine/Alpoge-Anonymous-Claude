module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart39
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_2472 (x y : FilteredRingGrading L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (x ⊞₂ y).step (a + b) := by
  rw [convex_measure_prop_lem_1492]
  exact le_iInf₂ fun c hc =>
    le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem convex_measure_le_lem_550 {x y : FilteredRingGrading L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) :
    x = y :=
  convex_measure_le_lem_930 h hm

theorem convex_measure_eq_lem_494 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) : x ⊞₂ y = z :=
  convex_measure_le_lem_550 (convex_measure_le_lem_646 h) (by rw [convex_measure_eq_lem_1062]; exact hm)

theorem convex_measure_eq_lem_4038 {x y z : FilteredRingGrading L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤
        s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine convex_measure_eq_lem_494 (fun a b => ?_) (by simp only [convex_measure_eq_lem_1062]; linarith)
  rw [convex_measure_prop_lem_1492 x (y ⊞₂ z), inf_comm]
  refine le_iInf₂ fun d (hd' : d < a + b) => ?_
  set c := (a + d - b) / 2 with hc
  have h : (x ⊞₂ y).step a ≤ ⨆ s : Finset ℝ, s.sup fun u => x.step u ⊓ y.step (c - u) := by
    rw [convex_measure_prop_lem_1492]
    exact (iInf₂_le c (mem_Iio.2 (by linarith))).trans
      (iSup_le fun u => le_iSup_of_le {u} (by rw [Finset.sup_singleton]))
  refine (inf_le_inf_left _ h).trans ?_
  rw [CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 (Monotone.directed_le fun _ _ => Finset.sup_mono)]
  refine iSup_le fun s => ?_
  rw [inf_comm]
  refine (hd s c b).trans (Finset.sup_le fun u _ => le_iSup_of_le u ?_)
  rw [inf_assoc]
  exact inf_le_inf_left _ ((convex_measure_le_lem_2472 y z (c - u) b).trans ((y ⊞₂ z).anti (by linarith)))

theorem tendsto_eq_lem_290 (y : FilteredRingGrading L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  simpa [y.bot, CoreArithmeticExtendNs4.val_bot] using CoreArithmeticExtendNs4.tendsto_eq_lem_404 y.anti

theorem convex_measure_prop_of_sum_lem_54 {L' J : Type*} [CoreArithmeticExtendNs4 L'] [Fintype J] (y : J → FilteredRingGrading L') {s : ℝ → L}
    (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, mass_2 L - val (s a) ≤ ∑ j, (mass_2 L' - val ((y j).step a))) : ConvexMeasureRingNs s := by
  have hmeas : Measurable fun a => val (s a) :=
    (show Antitone fun a => val (s a) from fun a b h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (anti h)).measurable
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ConvexMeasureNs2062.convex_measure_le_lem_460 (le_iInf₂ fun b hb => anti hb.le) ?_
    have hg := (tendsto_const_nhds (x := val (s a))).add (tendsto_finsetSum Finset.univ
      fun j _ => (tendsto_lt_lem_12 (y j) a).sub_const (val ((y j).step a)))
    simp only [sub_self, Finset.sum_const_zero, add_zero] at hg
    refine ge_of_tendsto hg (eventually_nhdsWithin_of_forall fun b hb => ?_)
    linarith [ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb), inc b a hb.le]
  · refine CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (le_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => mass_2 L - ∑ j, (mass_2 L' - val ((y j).step (-a)))) ?_ fun a => ?_)
    · have h := fun j => CoreArithmeticExtendNs4.tendsto_eq_of_mono_lem_2 (a := fun a => (y j).step (-a))
        fun a b hab => (y j).anti (neg_le_neg hab)
      simp only [neg_surjective.iSup_comp, FilteredRingGrading.top] at h
      simpa [mass_2] using (tendsto_const_nhds (x := mass_2 L)).sub (tendsto_finsetSum Finset.univ
        fun j _ => (tendsto_const_nhds (x := mass_2 L')).sub (h j))
    · linarith [lo (-a), ConvexMeasureNs2062.convex_measure_le_lem_2072 (le_iSup s (-a))]
  · refine CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (ge_of_tendsto' (x := (atTop : Filter ℝ))
      (f := fun a => ∑ j, val ((y j).step a)) ?_ fun a => ?_)
    · simpa using tendsto_finsetSum (Finset.univ : Finset J) fun j _ => tendsto_eq_lem_290 (y j)
    · exact (ConvexMeasureNs2062.convex_measure_le_lem_2072 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_eq_fld)
      (measurable_id.mul hmeas).aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (Eventually.of_forall fun a (ha : 0 < a) => ?_))
    simpa [abs_of_pos ha, abs_of_nonneg (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _), ← Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (hi a) ha.le
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_eq_fld_6.neg)
      (measurable_id.mul (measurable_const.sub hmeas)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).2
        (Eventually.of_forall fun a (ha : a < 0) => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_neg ha,
      abs_of_nonneg (sub_nonneg.2 (CoreArithmeticExtendNs4.convex_measure_le_lem_156 _))]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith [lo a]

theorem abs_integral_le_lem (x : FilteredRingGrading L) :
    x.integrable_integral_eq_of_tendsto_lem = ∫ a, (val (x.step a) - if a ≤ 0 then mass_2 L else 0) := by
  simpa only [convex_measure_eq_lem_2104, top_inf_eq, mass_2] using integral_le_lem_134 (⊤ : L) x

theorem abs_le_lem_1098 (hm : mass_2 L = 1) (x : FilteredRingGrading L) : |x.integrable_integral_eq_of_tendsto_lem| ≤ norm_integral_eq_of_measurable_lem x := by
  have h := abs_le_lem_606 (propIndicator (⊤ : L)) x
  rwa [convex_measure_eq_lem_2104, (pow_eq_one_iff_of_nonneg (a := norm_integral_eq_of_measurable_lem (propIndicator (⊤ : L))) dist_nonneg
    two_ne_zero).1 ((integral_eq_lem_300 ⊤).trans hm), one_mul] at h

end FilteredRingGrading
end PlacedTensorLiouville
