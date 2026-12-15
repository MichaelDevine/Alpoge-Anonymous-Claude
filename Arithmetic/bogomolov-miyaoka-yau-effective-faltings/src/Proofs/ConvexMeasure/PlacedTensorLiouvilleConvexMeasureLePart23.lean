module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2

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
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem convex_measure_le_lem_550 {x y : FilteredRingGrading L} (h : ∀ a, x.step a ≤ y.step a) (hm : y.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem) : x = y := by
  ext a
  exact ConvexMeasureNs2062.convex_measure_le_lem_460 (h a) (by rw [← convex_measure_eq_lem_1800, ← convex_measure_eq_lem_1800, convex_measure_eq_lem_3426 h hm])

theorem convex_measure_eq_lem_494 {x y z : FilteredRingGrading L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b))
    (hm : z.integrable_integral_eq_of_tendsto_lem ≤ x.integrable_integral_eq_of_tendsto_lem + y.integrable_integral_eq_of_tendsto_lem) : x ⊞₂ y = z :=
  convex_measure_le_lem_550 (convex_measure_le_lem_646 h) (by rwa [convex_measure_eq_lem_1062])

theorem convex_measure_eq_lem_4038 {x y z : FilteredRingGrading L} (hd : ∀ (s : Finset ℝ) (c t : ℝ),
      (s.sup fun a => x.step a ⊓ y.step (c - a)) ⊓ z.step t ≤ s.sup fun a => x.step a ⊓ y.step (c - a) ⊓ z.step t) :
    x ⊞₂ y ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  refine convex_measure_eq_lem_494 (fun s t => ?_) (by simp only [convex_measure_eq_lem_1062, add_assoc, le_refl])
  rw [(x ⊞₂ (y ⊞₂ z)).left]
  refine le_iInf₂ fun c hc => ?_
  have h₁ : (x ⊞₂ y).step s ≤ ⨆ u : Finset ℝ, u.sup fun a => x.step a ⊓ y.step (c - t - a) := by
    rw [convex_measure_prop_lem_1492]
    refine iInf₂_le_of_le (c - t) (by simpa [sub_lt_iff_lt_add] using hc) (iSup_le fun a => ?_)
    exact le_iSup_of_le {a} (by simp)
  refine (inf_le_inf_right _ h₁).trans ?_
  rw [inf_comm, CoreArithmeticExtendNs4.convex_measure_eq_lem_1236 (Monotone.directed_le fun u u' h => Finset.sup_mono h)]
  refine iSup_le fun u => ?_
  rw [inf_comm]
  refine (hd u _ t).trans (Finset.sup_le fun a _ => ?_)
  have h₂ := convex_measure_le_lem_2472 y z (c - t - a) t
  have h₃ := convex_measure_le_lem_2472 x (y ⊞₂ z) a (c - t - a + t)
  rw [show a + (c - t - a + t) = c by ring] at h₃
  rw [inf_assoc]
  exact (inf_le_inf_left _ h₂).trans h₃

theorem tendsto_eq_lem_290 (y : FilteredRingGrading L) : Tendsto (fun a => val (y.step a)) atTop (𝓝 0) := by
  have := CoreArithmeticExtendNs4.tendsto_eq_lem_404 y.anti
  rwa [y.bot, CoreArithmeticExtendNs4.val_bot] at this

theorem convex_measure_prop_of_sum_lem_54 {L' J : Type*} [CoreArithmeticExtendNs4 L'] [Fintype J] (y : J → FilteredRingGrading L') {s : ℝ → L} (anti : Antitone s)
    (inc : ∀ a b, a ≤ b → val (s a) - val (s b) ≤ ∑ j, (val ((y j).step a) - val ((y j).step b)))
    (hi : ∀ a, val (s a) ≤ ∑ j, val ((y j).step a))
    (lo : ∀ a, mass_2 L - val (s a) ≤ ∑ j, (mass_2 L' - val ((y j).step a))) : ConvexMeasureRingNs s := by
  have core_arithmetic_eq_lem_15176 : Antitone fun a => val (s a) := fun a b h => convex_measure_le_lem_2072 (anti h)
  refine ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · refine ConvexMeasureNs2062.convex_measure_le_lem_460 (le_iInf₂ fun b hb => anti (le_of_lt hb)) ?_
    have lim : Tendsto (fun b => val (s a) + ∑ j, (val ((y j).step b) - val ((y j).step a))) (𝓝[<] a)
        (𝓝 (val (s a))) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_lt_lem_12 (y j) a).sub_const (val ((y j).step a))).const_add (val (s a))
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    have := convex_measure_le_lem_2072 (iInf₂_le (f := fun b (_ : b ∈ Iio a) => s b) b hb)
    linarith [inc b a (le_of_lt hb)]
  · refine CoreArithmeticExtendNs4.convex_measure_le_lem_2720 ?_
    have lim : Tendsto (fun n : ℕ => mass_2 L - ∑ j, (mass_2 L' - val ((y j).step (-n)))) atTop (𝓝 (mass_2 L)) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_mono_eq_lem (y j)).const_sub (mass_2 L')).const_sub (mass_2 L)
    refine le_of_tendsto' lim fun n => ?_
    have := convex_measure_le_lem_2072 (le_iSup s (-n))
    linarith [lo (-n)]
  · refine CoreArithmeticExtendNs4.convex_measure_le_lem_4276 ?_
    have lim : Tendsto (fun a => ∑ j, val ((y j).step a)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun j _ => tendsto_eq_lem_290 (y j)
    exact ge_of_tendsto' lim fun a => (convex_measure_le_lem_2072 (iInf_le s a)).trans (hi a)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_eq_fld)
      (measurable_id.mul core_arithmetic_eq_lem_15176.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    rw [← Finset.mul_sum, Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (convex_measure_le_lem_4022 _))]
    exact mul_le_mul_of_nonneg_left (hi a) (le_of_lt ha)
  · refine Integrable.mono' (integrable_finsetSum Finset.univ fun j _ => (y j).integrable_eq_fld_6).neg
      (measurable_id.mul (measurable_const.sub core_arithmetic_eq_lem_15176.measurable)).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [Pi.neg_apply, ← Finset.mul_sum,
      Real.norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ha) (sub_nonneg.2 (convex_measure_le_lem_156 _)))]
    exact neg_le_neg (mul_le_mul_of_nonpos_left (lo a) (le_of_lt ha))

theorem abs_integral_le_lem (x : FilteredRingGrading L) : x.integrable_integral_eq_of_tendsto_lem = ∫ a, (val (x.step a) - if a ≤ 0 then mass_2 L else 0) := by
  simpa [abs_eq_zero_lem_96, convex_measure_eq_lem_1096, mass_2] using integral_le_lem_134 ⊤ x

theorem abs_le_lem_1098 (hm : mass_2 L = 1) (x : FilteredRingGrading L) : |x.integrable_integral_eq_of_tendsto_lem| ≤ norm_integral_eq_of_measurable_lem x := by
  have h := abs_le_lem_606 (propIndicator (⊤ : L)) x
  have h₁ : norm_integral_eq_of_measurable_lem (propIndicator (⊤ : L)) = 1 :=
    (sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) zero_le_one).1 (by rw [integral_eq_lem_300, one_pow]; exact hm)
  rwa [h₁, abs_eq_zero_lem_96, convex_measure_eq_lem_1096, one_mul, one_mul] at h

end FilteredRingGrading
end PlacedTensorLiouville
