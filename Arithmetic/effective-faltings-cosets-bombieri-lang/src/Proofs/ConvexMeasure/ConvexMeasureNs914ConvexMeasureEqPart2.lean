module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart26

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_lem_3104 (x y : FilteredRingGrading L) (a b : ℝ) :
    complex_analytic_eq_lem_698 x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have h := measureReal_union (μ := complex_analytic_eq_lem_698 x y) (s₁ := Ici a ×ˢ Iio b) (s₂ := Ici a ×ˢ Ici b)
    (disjoint_prod.2 (.inr (Iio_disjoint_Ici le_rfl))) (measurableSet_Ici.prod measurableSet_Ici)
  rw [← prod_union, Iio_union_Ici, convex_measure_eq_lem_1912, tendsto_eq_lem_66] at h
  rw [rel, h, add_sub_cancel_right, ofReal_measureReal]

theorem measurable_eq_lem_24 (x y : FilteredRingGrading L) (r : ℝ) : Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  have m₁ : Antitone fun a => val (x.step a) := fun a b h => ConvexMeasureNs2062.convex_measure_le_lem_2072 (x.anti h)
  have m₂ : Antitone fun a => val (x.step a ⊓ y.step (a - r)) := fun a b h =>
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (inf_le_inf (x.anti h) (y.anti (sub_le_sub_right h r)))
  exact m₁.measurable.sub m₂.measurable

theorem integral_eq_lem_316 (x y : FilteredRingGrading L) (r : ℝ) : ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂complex_analytic_eq_lem_698 x y := by
  have hs : MeasurableSet {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1 ∧ q.2.2 < q.1 - r} := by measurability
  have swap := (Measure.prod_apply (μ := volume) (ν := complex_analytic_eq_lem_698 x y) hs).symm.trans (Measure.prod_apply_symm hs)
  simp only [← convex_measure_eq_lem_3104]
  refine swap.trans (lintegral_congr fun p => ?_)
  rw [show p.1 - p.2 - r = p.1 - (p.2 + r) by ring, ← Real.volume_Ioc]
  congr 1
  ext a
  simp [and_comm, lt_sub_iff_add_lt]

theorem integrable_eq_lem_78 (x y : FilteredRingGrading L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)

theorem integrable_integral_eq_lem_12 (x y : FilteredRingGrading L) (r : ℝ) : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (complex_analytic_eq_lem_698 x y) :=
  (((integrable_eq_lem_78 x y).integrable one_le_two).sub (integrable_const r)).pos_part

theorem integral_eq_lem_166 (x y : FilteredRingGrading L) (r : ℝ) : ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂complex_analytic_eq_lem_698 x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂complex_analytic_eq_lem_698 x y := by
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_integral_eq_lem_12 x y r) (.of_forall fun p => le_max_right _ _)]
  simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_le, max_eq_left]

theorem integrable_integral_eq_lem_6 (x y : FilteredRingGrading L) (r : ℝ) : Integrable fun a => rel (x.step a) (y.step (a - r)) := by
  refine ⟨(measurable_eq_lem_24 x y r).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun a => convex_measure_le_lem_3808 _ _), integral_eq_lem_316, ← integral_eq_lem_166]
  exact ENNReal.ofReal_lt_top

theorem convex_measure_le_lem_4006 (x y : FilteredRingGrading L) (r : ℝ) : 0 ≤ coeffAbsSumDef x y r := integral_nonneg fun _ => convex_measure_le_lem_3808 _ _

theorem convex_measure_eq_lem_1802 (x y : FilteredRingGrading L) (r : ℝ) :
    ENNReal.ofReal (coeffAbsSumDef x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_integral_eq_lem_6 x y r) (.of_forall fun _ => convex_measure_le_lem_3808 _ _)

theorem convex_measure_eq_lem_6880 (x y : FilteredRingGrading L) (r : ℝ) : coeffAbsSumDef x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂complex_analytic_eq_lem_698 x y := by
  refine (ENNReal.ofReal_eq_ofReal_iff (convex_measure_le_lem_4006 x y r) (integral_nonneg fun p => le_max_right _ _)).1 ?_
  rw [convex_measure_eq_lem_1802, integral_eq_lem_316]
  exact (integral_eq_lem_166 x y r).symm

theorem integral_eq_lem_276 (x y : FilteredRingGrading L) : Antitone (coeffAbsSumDef x y) := fun r r' h =>
  integral_mono (integrable_integral_eq_lem_6 x y r') (integrable_integral_eq_lem_6 x y r) fun a =>
    convex_measure_le_lem_3936 _ (y.anti (sub_le_sub_left h a))

theorem integral_eq_lem_334 (u : ℝ) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  have cut : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ∫⁻ r in Ioc (0:ℝ) (max u 0), ENNReal.ofReal (u - r) := by
    rw [← Ioc_union_Ioi_eq_Ioi (le_max_right u 0), lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      setLIntegral_eq_zero measurableSet_Ioi, add_zero]
    exact fun r hr => ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((le_max_left u 0).trans (le_of_lt hr)))
  rcases le_total u 0 with h | h
  · simp [cut, h]
  · rw [cut, max_eq_left h, ← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Ioc (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
      ← intervalIntegral.integral_of_le h]
    congr 1
    rw [intervalIntegral.integral_sub (by simp) (by simp)]
    simp
    ring

theorem integrable_eq_lem_192 (x y : FilteredRingGrading L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (complex_analytic_eq_lem_698 x y) :=
  (integrable_eq_lem_78 x y).pos_part.integrable_sq.div_const 2

theorem integral_eq_lem_362 (x y : FilteredRingGrading L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (coeffAbsSumDef x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂complex_analytic_eq_lem_698 x y) := by
  simp only [convex_measure_eq_lem_1802, integral_eq_lem_316]
  rw [lintegral_lintegral_swap (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal (integrable_eq_lem_192 x y) (.of_forall fun p => by positivity)]
  simp only [integral_eq_lem_334]

theorem integrable_eq_lem_38 (x y : FilteredRingGrading L) : IntegrableOn (coeffAbsSumDef x y) (Ioi 0) := by
  refine ⟨(integral_eq_lem_276 x y).measurable.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall (convex_measure_le_lem_4006 x y)), integral_eq_lem_362]
  exact ENNReal.ofReal_lt_top

theorem integral_eq_lem_392 (x y : FilteredRingGrading L) :
    ∫ r in Ioi (0:ℝ), coeffAbsSumDef x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂complex_analytic_eq_lem_698 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (convex_measure_le_lem_4006 x y)) (integral_nonneg fun p => by positivity),
    ← integral_eq_lem_362, ofReal_integral_eq_lintegral_ofReal (integrable_eq_lem_38 x y) (.of_forall (convex_measure_le_lem_4006 x y))]

theorem integral_eq_lem_186 (x y : FilteredRingGrading L) :
    integralDef_40 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), coeffAbsSumDef x y r) + ∫ r in Ioi (0:ℝ), coeffAbsSumDef y x r) := by
  rw [integralDef_40, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (convex_measure_le_lem_4006 _ _ _) (convex_measure_le_lem_4006 _ _ _))),
    integral_add (integrable_eq_lem_38 x y) (integrable_eq_lem_38 y x)]

theorem integral_eq_lem_296 (x y : FilteredRingGrading L) : integralDef_40 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂complex_analytic_eq_lem_698 x y := by
  have int := integrable_eq_lem_192 y x
  rw [measurable_tendsto_mono_eq_lem x y] at int
  have convex_measure_eq_lem_2568 : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (complex_analytic_eq_lem_698 x y) := int.comp_measurable measurable_swap
  rw [integral_eq_lem_186, integral_eq_lem_392, integral_eq_lem_392, measurable_tendsto_mono_eq_lem x y, integral_map (by fun_prop) (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_eq_lem_192 x y) convex_measure_eq_lem_2568, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  rcases le_total p.1 p.2 with h | h
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring
  · simp only [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h)]; ring

end PlacedTensorLiouville.ConvexMeasureNs914
