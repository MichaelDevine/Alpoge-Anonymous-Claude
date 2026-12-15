module

public import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureEqPart4

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem sqrt_eq_zero_lem_4 (x y : FilteredRingGrading L) : 0 ≤ integralDef_40 x y := Real.sqrt_nonneg _

theorem convex_measure_eq_zero_lem_1090 {x y : FilteredRingGrading L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : coeffAbsSumDef x y r = 0 := by
  simp [FilteredRingGrading.coeffAbsSumDef, ConvexMeasureNs2062.convex_measure_eq_zero_lem_766 (h _)]

theorem convex_measure_eq_zero_lem_1020 (x : FilteredRingGrading L) : integralDef_40 x x = 0 := by
  rw [integralDef_40, setIntegral_eq_zero_of_forall_eq_zero fun r (hr : r ∈ Ioi 0) => by
    rw [convex_measure_eq_zero_lem_1090 fun a => x.anti (by linarith [mem_Ioi.1 hr] : a - r ≤ a), add_zero]]
  simp

theorem integral_le_lem_18 (x y z : FilteredRingGrading L) (r r' : ℝ) : coeffAbsSumDef x z (r + r') ≤ coeffAbsSumDef x y r + coeffAbsSumDef y z r' := by
  have h2 := (integrable_integral_eq_lem_6 y z r').comp_sub_right r
  unfold FilteredRingGrading.coeffAbsSumDef
  rw [← integral_sub_right_eq_self (fun a => ConvexMeasureNs2062.rel (y.step a) (z.step (a - r'))) r,
    ← integral_add (integrable_integral_eq_lem_6 x y r) h2]
  refine integral_mono (integrable_integral_eq_lem_6 x z _) ((integrable_integral_eq_lem_6 x y r).add h2) fun a => ?_
  simpa only [sub_sub] using ConvexMeasureNs2062.convex_measure_le_lem_2974 (x.step a) (y.step (a - r)) (z.step (a - r - r'))

theorem integral_le_lem_86 (x y z : FilteredRingGrading L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), coeffAbsSumDef x z r ≤
      s⁻¹ * (∫ r in Ioi (0:ℝ), coeffAbsSumDef x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), coeffAbsSumDef y z r := by
  have key : ∀ (u v : FilteredRingGrading L) {c : ℝ}, 0 < c →
      ∫ r in Ioi (0:ℝ), coeffAbsSumDef u v (c * r) = c⁻¹ * ∫ r in Ioi (0:ℝ), coeffAbsSumDef u v r := fun u v c hc => by
    rw [integral_comp_mul_left_Ioi (coeffAbsSumDef u v) 0 hc, mul_zero, smul_eq_mul]
  have int : ∀ (u v : FilteredRingGrading L) {c : ℝ}, 0 < c → IntegrableOn (fun r => coeffAbsSumDef u v (c * r)) (Ioi 0) :=
    fun u v c hc => (integrableOn_Ioi_comp_mul_left_iff (coeffAbsSumDef u v) 0 hc).2 (by
      simpa using integrable_eq_lem_38 u v)
  rw [← key x y hs, ← key y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine setIntegral_mono (integrable_eq_lem_38 x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have e := integral_le_lem_18 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at e

theorem convex_measure_le_lem_3958 (x y z : FilteredRingGrading L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    integralDef_40 x z ^ 2 ≤ s⁻¹ * integralDef_40 x y ^ 2 + t⁻¹ * integralDef_40 y z ^ 2 := by
  simp only [integral_eq_lem_186]
  linarith [integral_le_lem_86 x y z hs ht h, integral_le_lem_86 z y x ht hs (by linarith)]

private theorem convex_measure_le_lem_68 {x y : FilteredRingGrading L} (h : integralDef_40 x y = 0) (a : ℝ) : x.step a ≤ y.step a := by
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun p : ℝ × ℝ => (p.1 - p.2) ^ 2)
    (fun p => sq_nonneg _) (integrable_eq_lem_78 x y).integrable_sq).1 (by rw [← integral_eq_lem_296, h]; norm_num)
  have hd : complex_analytic_eq_lem_698 x y (Ici a ×ˢ Iio a) = 0 := measure_mono_null (fun p hp =>
    (pow_pos (sub_pos.2 (lt_of_lt_of_le hp.2 hp.1)) 2).ne') (ae_iff.1 hae)
  exact ConvexMeasureNs2062.convex_measure_le_lem_1886 (ENNReal.ofReal_eq_zero.1 ((convex_measure_eq_lem_3104 x y a a).symm.trans hd))

theorem convex_measure_eq_lem_7302 {x y : FilteredRingGrading L} (h : integralDef_40 x y = 0) : x = y :=
  FilteredRingGrading.ext (funext fun a => le_antisymm (convex_measure_le_lem_68 h a)
    (convex_measure_le_lem_68 (by simpa only [integralDef_40, add_comm] using h) a))

theorem convex_measure_eq_zero_lem_124 (x y z : FilteredRingGrading L) : integralDef_40 x z ≤ integralDef_40 x y + integralDef_40 y z := by
  rcases (sqrt_eq_zero_lem_4 x y).eq_or_lt with h0 | ha
  · simp [convex_measure_eq_lem_7302 h0.symm, convex_measure_eq_zero_lem_1020]
  rcases (sqrt_eq_zero_lem_4 y z).eq_or_lt with h0 | hb
  · simp [convex_measure_eq_lem_7302 h0.symm, convex_measure_eq_zero_lem_1020]
  have hab := add_pos ha hb
  have key := convex_measure_le_lem_3958 x y z (div_pos ha hab) (div_pos hb hab) (by field_simp)
  rw [inv_div, inv_div, div_mul_eq_mul_div, div_mul_eq_mul_div, sq (integralDef_40 x y), sq (integralDef_40 y z),
    ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ ha.ne', mul_div_cancel_right₀ _ hb.ne'] at key
  nlinarith [sqrt_eq_zero_lem_4 x z]

theorem measurable_abs_integral_eq_lem (x y : FilteredRingGrading L) : Measurable fun a => convexMeasureDef_34 (x.step a) (y.step a) := by
  simpa only [convex_measure_le_lem_906, sub_zero, Pi.add_def] using (measurable_eq_lem_24 x y 0).add (measurable_eq_lem_24 y x 0)

private theorem abs_eq_lem_296 (u : ℝ) :
    ENNReal.ofReal |u| = ENNReal.ofReal u + ENNReal.ofReal (-u) := by
  rcases le_total 0 u with h | h <;>
    simp [h, abs_of_nonneg, abs_of_nonpos, ENNReal.ofReal_of_nonpos]

theorem abs_integral_eq_lem_6 (x y : FilteredRingGrading L) :
    ∫⁻ a, ENNReal.ofReal (convexMeasureDef_34 (x.step a) (y.step a)) =
      ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂complex_analytic_eq_lem_698 x y := by
  have e1 := integral_eq_lem_316 x y 0
  have e2 := integral_eq_lem_316 y x 0
  have h0 := measurable_eq_lem_24 x y 0
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (p.1 - p.2) :=
    (measurable_fst.sub measurable_snd).ennreal_ofReal
  simp only [sub_zero] at e1 e2 h0
  rw [measurable_tendsto_mono_eq_lem, lintegral_map hm measurable_swap] at e2
  simp_rw [convex_measure_le_lem_906, abs_eq_lem_296, ENNReal.ofReal_add (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _) (ConvexMeasureNs2062.convex_measure_le_lem_3808 _ _)]
  rw [lintegral_add_left h0.ennreal_ofReal, lintegral_add_left hm, e1, e2]
  simp only [Prod.fst_swap, Prod.snd_swap, neg_sub]

theorem integrable_eq_lem_142 (x y : FilteredRingGrading L) : Integrable fun a => convexMeasureDef_34 (x.step a) (y.step a) := by
  exact ((integrable_integral_eq_lem_6 x y 0).add (integrable_integral_eq_lem_6 y x 0)).congr
    (.of_forall fun a => by simp [convex_measure_le_lem_906])

theorem measurable_abs_integral_le_lem (x y : FilteredRingGrading L) : ∫ a, convexMeasureDef_34 (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂complex_analytic_eq_lem_698 x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => convex_measure_le_lem_3026 _ _)
      (measurable_abs_integral_eq_lem x y).aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (.of_forall fun p : ℝ × ℝ => abs_nonneg (p.1 - p.2)) (by fun_prop), abs_integral_eq_lem_6]

theorem integral_le_of_measurable_lem_14 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hm : 0 < μ.real univ := measureReal_univ_pos
  set m := μ.real univ
  set I := ∫ ω, f ω ∂μ
  have hA := hf.integrable_sq.const_mul (m ^ 2)
  have hB := (hf.integrable one_le_two).const_mul (2 * m * I)
  have key : 0 ≤ ∫ ω, m ^ 2 * f ω ^ 2 - 2 * m * I * f ω + I ^ 2 ∂μ :=
    integral_nonneg fun ω => by rw [Pi.zero_apply]; nlinarith [sq_nonneg (m * f ω - I)]
  rw [integral_add (f := fun ω => m ^ 2 * f ω ^ 2 - 2 * m * I * f ω) (hA.sub hB)
    (integrable_const _), integral_sub hA hB, integral_const_mul, integral_const_mul,
    integral_const, smul_eq_mul] at key
  nlinarith

theorem integrable_integral_le_lem_10 (x y : FilteredRingGrading L) : ∫ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ √(mass_2 L) * integralDef_40 x y := by
  have h := integral_le_of_measurable_lem_14 (integrable_eq_lem_78 x y).norm
  simp only [Real.norm_eq_abs, sq_abs, measurable_eq_lem_174] at h
  rw [← integral_eq_lem_296] at h
  rw [← Real.sqrt_sq (sqrt_eq_zero_lem_4 x y), ← Real.sqrt_mul CoreArithmeticExtendNs4.fin_place_log_le_lem, measurable_abs_integral_le_lem]
  exact (le_abs_self _).trans (Real.abs_le_sqrt h)

end PlacedTensorLiouville.ConvexMeasureNs914
