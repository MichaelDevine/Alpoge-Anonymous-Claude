module

public import Proofs.ConvexMeasure.ConvexMeasureNs914ConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs914
open ConvexMeasureNs2062 FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem sqrt_eq_zero_lem_4 (x y : FilteredRingGrading L) : 0 ≤ integralDef_40 x y := Real.sqrt_nonneg _

theorem convex_measure_eq_zero_lem_1090 {x y : FilteredRingGrading L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : coeffAbsSumDef x y r = 0 := by
  simp only [coeffAbsSumDef, fun a => convex_measure_eq_zero_lem_766 (h a), integral_zero]

theorem convex_measure_eq_zero_lem_1020 (x : FilteredRingGrading L) : integralDef_40 x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), coeffAbsSumDef x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    convex_measure_eq_zero_lem_1090 fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using integral_eq_lem_186 x x

theorem integral_le_lem_18 (x y z : FilteredRingGrading L) (r r' : ℝ) : coeffAbsSumDef x z (r + r') ≤ coeffAbsSumDef x y r + coeffAbsSumDef y z r' := by
  have shift : coeffAbsSumDef y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integrable_integral_eq_lem_6 y z r').comp_sub_right r
  rw [shift, coeffAbsSumDef, coeffAbsSumDef, ← integral_add (integrable_integral_eq_lem_6 x y r) int]
  refine integral_mono (integrable_integral_eq_lem_6 x z _) ((integrable_integral_eq_lem_6 x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact convex_measure_le_lem_2974 _ _ _

theorem integral_le_lem_86 (x y z : FilteredRingGrading L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), coeffAbsSumDef x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), coeffAbsSumDef x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), coeffAbsSumDef y z r := by
  have int : ∀ (x y : FilteredRingGrading L) {s : ℝ}, 0 < s → IntegrableOn (fun r => coeffAbsSumDef x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (coeffAbsSumDef x y) 0 hs).2 (by simpa using integrable_eq_lem_38 x y)
  have scale : ∀ (x y : FilteredRingGrading L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), coeffAbsSumDef x y r = ∫ r in Ioi (0:ℝ), coeffAbsSumDef x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (coeffAbsSumDef x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrable_eq_lem_38 x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := integral_le_lem_18 x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem convex_measure_le_lem_3958 (x y z : FilteredRingGrading L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    integralDef_40 x z ^ 2 ≤ s⁻¹ * integralDef_40 x y ^ 2 + t⁻¹ * integralDef_40 y z ^ 2 := by
  have h₁ := integral_le_lem_86 x y z hs ht h
  have h₂ := integral_le_lem_86 z y x ht hs (by linarith)
  simp only [integral_eq_lem_186]
  linarith

theorem convex_measure_eq_zero_lem_124 (x y z : FilteredRingGrading L) : integralDef_40 x z ≤ integralDef_40 x y + integralDef_40 y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = integralDef_40 x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = integralDef_40 y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [sqrt_eq_zero_lem_4 x y]
  have b₀ : 0 < b := by linarith [sqrt_eq_zero_lem_4 y z]
  have le : integralDef_40 x z ^ 2 ≤ (a + b) ^ 2 :=
    calc integralDef_40 x z ^ 2 ≤ (a / (a + b))⁻¹ * integralDef_40 x y ^ 2 + (b / (a + b))⁻¹ * integralDef_40 y z ^ 2 :=
          convex_measure_le_lem_3958 x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact sqrt_eq_zero_lem_4 _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_abs_integral_eq_lem (x y : FilteredRingGrading L) : Measurable fun a => convexMeasureDef_34 (x.step a) (y.step a) := by
  simpa only [convex_measure_le_lem_906, sub_zero] using (measurable_eq_lem_24 x y 0).fun_add (measurable_eq_lem_24 y x 0)

theorem abs_integral_eq_lem_6 (x y : FilteredRingGrading L) :
    ∫⁻ a, ENNReal.ofReal (convexMeasureDef_34 (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂complex_analytic_eq_lem_698 x y := by
  have h₁ := integral_eq_lem_316 x y 0
  have h₂ := integral_eq_lem_316 y x 0
  have m₁ := measurable_eq_lem_24 x y 0
  rw [measurable_tendsto_mono_eq_lem x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [convex_measure_le_lem_906, fun a b => ENNReal.ofReal_add (convex_measure_le_lem_3808 (L := L) a b) (convex_measure_le_lem_3808 b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrable_eq_lem_142 (x y : FilteredRingGrading L) : Integrable fun a => convexMeasureDef_34 (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (integrable_integral_eq_lem_6 x y 0).add (integrable_integral_eq_lem_6 y x 0)
  simpa only [convex_measure_le_lem_906, sub_zero] using int

theorem measurable_abs_integral_le_lem (x y : FilteredRingGrading L) : ∫ a, convexMeasureDef_34 (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂complex_analytic_eq_lem_698 x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => convex_measure_le_lem_3026 _ _) (integrable_eq_lem_142 x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), abs_integral_eq_lem_6]

theorem integral_le_of_measurable_lem_14 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have convexMeasureDef_116 : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero convexMeasureDef_116
  rw [discrim] at this
  linarith

theorem integrable_integral_le_lem_10 (x y : FilteredRingGrading L) : ∫ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ √(mass_2 L) * integralDef_40 x y := by
  have cs := integral_le_of_measurable_lem_14 (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (complex_analytic_eq_lem_698 x y) from (integrable_eq_lem_78 x y).abs)
  simp only [sq_abs, ← integral_eq_lem_296, measurable_eq_lem_174] at cs
  rw [measurable_abs_integral_le_lem]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (sqrt_eq_zero_lem_4 x y))).2
  rwa [mul_pow, Real.sq_sqrt CoreArithmeticExtendNs4.fin_place_log_le_lem]

theorem convex_measure_eq_lem_7302 {x y : FilteredRingGrading L} (h : integralDef_40 x y = 0) : x = y := by
  have zero : ∫ a, convexMeasureDef_34 (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integrable_integral_le_lem_10 x y) (integral_nonneg fun a => convex_measure_le_lem_3026 _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => convex_measure_le_lem_3026 _ _) (integrable_eq_lem_142 x y)] at zero
  exact convex_measure_le_lem_124 (Measure.dense_of_ae zero) fun a ha => convex_measure_eq_lem_270 ha

end PlacedTensorLiouville.ConvexMeasureNs914
