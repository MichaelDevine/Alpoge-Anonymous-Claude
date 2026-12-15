module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_eq_lem_3104 (x y : FilteredRingGrading L) (a b : ℝ) :
    complex_analytic_eq_lem_698 x y (Ici a ×ˢ Iio b) = ENNReal.ofReal (rel (x.step a) (y.step b)) := by
  have hs : Ici a ×ˢ Iio b = (Ici a ×ˢ univ) \ (Ici a ×ˢ Ici b) := by
    ext; simp +contextual [Prod.le_def]
  rw [← ofReal_measureReal, hs, measureReal_sdiff (prod_mono le_rfl (subset_univ _))
    (measurableSet_Ici.prod measurableSet_Ici), convex_measure_eq_lem_1912, tendsto_eq_lem_66, rel]

theorem measurable_eq_lem_24 (x y : FilteredRingGrading L) (r : ℝ) :
    Measurable fun a => rel (x.step a) (y.step (a - r)) := by
  exact (Antitone.measurable fun a b h => FilteredRingGrading.convex_measure_le_lem_2072 (x.anti h)).sub <| Antitone.measurable
    fun a b h => FilteredRingGrading.convex_measure_le_lem_2072 (inf_le_inf (x.anti h) (y.anti (by linarith)))

theorem integral_eq_lem_316 (x y : FilteredRingGrading L) (r : ℝ) :
    ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂complex_analytic_eq_lem_698 x y := by
  set E : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1 ∧ q.1.2 < q.2 - r}
  have hE : MeasurableSet E :=
    (measurableSet_le measurable_snd measurable_fst.fst).inter
      (measurableSet_lt measurable_fst.snd (measurable_snd.sub_const r))
  calc _ = ∫⁻ a, complex_analytic_eq_lem_698 x y ((fun p => (p, a)) ⁻¹' E) := lintegral_congr fun a => by
        rw [← convex_measure_eq_lem_3104]; rfl
    _ = ∫⁻ p, volume (Prod.mk p ⁻¹' E) ∂complex_analytic_eq_lem_698 x y := by
        rw [← Measure.prod_apply_symm hE, Measure.prod_apply hE]
    _ = _ := lintegral_congr fun p => by
        have : Prod.mk p ⁻¹' E = Ioc (p.2 + r) p.1 := by
          ext; simp [E, lt_sub_iff_add_lt, and_comm]
        rw [this, Real.volume_Ioc, sub_sub]

theorem integrable_eq_lem_78 (x y : FilteredRingGrading L) : MemLp (fun p : ℝ × ℝ => p.1 - p.2) 2 (complex_analytic_eq_lem_698 x y) :=
  (convex_measure_eq_lem_2558 x y).sub (convex_measure_eq_lem_464 x y)

theorem integrable_integral_eq_lem_12 (x y : FilteredRingGrading L) (r : ℝ) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - r) 0) (complex_analytic_eq_lem_698 x y) :=
  (((integrable_eq_lem_78 x y).integrable (by norm_num)).sub (integrable_const r)).pos_part

theorem integral_eq_lem_166 (x y : FilteredRingGrading L) (r : ℝ) :
    ENNReal.ofReal (∫ p, max (p.1 - p.2 - r) 0 ∂complex_analytic_eq_lem_698 x y) =
    ∫⁻ p, ENNReal.ofReal (p.1 - p.2 - r) ∂complex_analytic_eq_lem_698 x y := by
  simp [ofReal_integral_eq_lintegral_ofReal (integrable_integral_eq_lem_12 x y r)
    (ae_of_all _ fun _ => le_max_right _ _)]

theorem integrable_integral_eq_lem_6 (x y : FilteredRingGrading L) (r : ℝ) :
    Integrable fun a => rel (x.step a) (y.step (a - r)) :=
  ⟨(measurable_eq_lem_24 x y r).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => convex_measure_le_lem_3808 _ _)).2 (by simp [integral_eq_lem_316, ← integral_eq_lem_166])⟩

theorem convex_measure_le_lem_4006 (x y : FilteredRingGrading L) (r : ℝ) : 0 ≤ coeffAbsSumDef x y r :=
  integral_nonneg fun _ => convex_measure_le_lem_3808 _ _

theorem convex_measure_eq_lem_1802 (x y : FilteredRingGrading L) (r : ℝ) :
    ENNReal.ofReal (coeffAbsSumDef x y r) = ∫⁻ a, ENNReal.ofReal (rel (x.step a) (y.step (a - r))) :=
  ofReal_integral_eq_lintegral_ofReal (integrable_integral_eq_lem_6 x y r) (ae_of_all _ fun _ => convex_measure_le_lem_3808 _ _)

theorem convex_measure_eq_lem_6880 (x y : FilteredRingGrading L) (r : ℝ) : coeffAbsSumDef x y r = ∫ p, max (p.1 - p.2 - r) 0 ∂complex_analytic_eq_lem_698 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (convex_measure_le_lem_4006 x y r)
    (integral_nonneg fun p : ℝ × ℝ => le_max_right (p.1 - p.2 - r) 0),
    convex_measure_eq_lem_1802, integral_eq_lem_316, integral_eq_lem_166]

theorem integral_eq_lem_276 (x y : FilteredRingGrading L) : Antitone (coeffAbsSumDef x y) := fun r s h => by
  rw [convex_measure_eq_lem_6880, convex_measure_eq_lem_6880]
  exact integral_mono (integrable_integral_eq_lem_12 x y s) (integrable_integral_eq_lem_12 x y r)
    fun p => max_le_max (by linarith) le_rfl

theorem integral_eq_lem_334 (u : ℝ) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (u - r) = ENNReal.ofReal (max u 0 ^ 2 / 2) := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : 0 < r) => ENNReal.ofReal_of_nonpos (by linarith))]
    simp
  rw [max_eq_left hu, ← Ioc_union_Ioi_eq_Ioi hu,
    lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioi
      (fun r (hr : u < r) => ENNReal.ofReal_of_nonpos (by linarith)), lintegral_zero, add_zero,
    ← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun r : ℝ => u - r).integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => sub_nonneg.2 hr.2),
    ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp [integral_id]; ring_nf

theorem integrable_eq_lem_192 (x y : FilteredRingGrading L) :
    Integrable (fun p : ℝ × ℝ => max (p.1 - p.2) 0 ^ 2 / 2) (complex_analytic_eq_lem_698 x y) :=
  (integrable_eq_lem_78 x y).pos_part.integrable_sq.div_const 2

theorem integral_eq_lem_362 (x y : FilteredRingGrading L) : ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (coeffAbsSumDef x y r) =
    ENNReal.ofReal (∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂complex_analytic_eq_lem_698 x y) := by
  simp_rw [convex_measure_eq_lem_1802, integral_eq_lem_316]
  rw [lintegral_lintegral_swap (by fun_prop), ofReal_integral_eq_lintegral_ofReal
    (integrable_eq_lem_192 x y) (ae_of_all _ fun _ => by positivity)]
  simp_rw [integral_eq_lem_334]

theorem integrable_eq_lem_38 (x y : FilteredRingGrading L) : IntegrableOn (coeffAbsSumDef x y) (Ioi 0) :=
  ⟨(integral_eq_lem_276 x y).measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (convex_measure_le_lem_4006 x y))).2
      (by simp [integral_eq_lem_362])⟩

theorem integral_eq_lem_392 (x y : FilteredRingGrading L) :
    ∫ r in Ioi (0:ℝ), coeffAbsSumDef x y r = ∫ p, max (p.1 - p.2) 0 ^ 2 / 2 ∂complex_analytic_eq_lem_698 x y := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (convex_measure_le_lem_4006 x y))
    (integral_nonneg fun _ => by positivity), ← integral_eq_lem_362,
    ofReal_integral_eq_lintegral_ofReal (integrable_eq_lem_38 x y) (ae_of_all _ (convex_measure_le_lem_4006 x y))]

theorem integral_eq_lem_186 (x y : FilteredRingGrading L) :
    integralDef_40 x y ^ 2 = 2 * ((∫ r in Ioi (0:ℝ), coeffAbsSumDef x y r) + ∫ r in Ioi (0:ℝ), coeffAbsSumDef y x r) := by
  rw [integralDef_40, Real.sq_sqrt (mul_nonneg zero_le_two
    (integral_nonneg fun r => add_nonneg (convex_measure_le_lem_4006 x y r) (convex_measure_le_lem_4006 y x r))),
    integral_add (integrable_eq_lem_38 x y) (integrable_eq_lem_38 y x)]

theorem integral_eq_lem_296 (x y : FilteredRingGrading L) : integralDef_40 x y ^ 2 = ∫ p, (p.1 - p.2) ^ 2 ∂complex_analytic_eq_lem_698 x y := by
  have hneg : Integrable (fun p : ℝ × ℝ => max (p.2 - p.1) 0 ^ 2 / 2) (complex_analytic_eq_lem_698 x y) :=
    ((convex_measure_eq_lem_464 x y).sub (convex_measure_eq_lem_2558 x y)).pos_part.integrable_sq.div_const 2
  rw [integral_eq_lem_186, integral_eq_lem_392 x y, integral_eq_lem_392 y x, measurable_tendsto_mono_eq_lem x y,
    integral_map measurable_swap.aemeasurable (by fun_prop)]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [← integral_add (integrable_eq_lem_192 x y) hneg, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  rcases le_total p.1 p.2 with h | h <;> simp [h] <;> ring

end PlacedTensorLiouville.ConvexMeasureNs914
