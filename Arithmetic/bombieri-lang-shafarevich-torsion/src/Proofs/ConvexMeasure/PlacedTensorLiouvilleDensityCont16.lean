module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart35

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2062
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs166

variable (ξ η : ConvexMeasureNs1422 Λ M) (s : OnePoint K) (z z' : M.F) (x : ConvexMeasureNs1758 Λ M)

section Density
@[reducible] local instance h_step_hyp_7930 : MetricSpace (ConvexMeasureNs1758 Λ M) := ConvexMeasureNs2062.convexMeasureDef_22

private theorem cont_prop_lem_16 {Y : Type*} [PseudoMetricSpace Y] {F : ConvexMeasureNs1758 Λ M → Y} (C : ℝ)
    (h : ∀ x y, dist (F x) (F y) ≤ C * √(convexMeasureDef_34 x y)) : Continuous F := continuous_iff_continuousAt.2 fun y => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ?_)
  have lim : Tendsto (fun x => convexMeasureDef_34 x y) (𝓝 y) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  simpa using lim.sqrt.const_mul C

private theorem cont_eq_lem_146 : Continuous (ConvexMeasureNs1758.convex_measure_le_lem_46 s z : ConvexMeasureNs1758 Λ M → ℝ) := cont_prop_lem_16 (norm_integral_eq_of_measurable_lem z) fun x y =>
  abs_sub_le_iff.2 ⟨ConvexMeasureNs1758.matrix_linear_le_lem_660 s z x y, convex_measure_le_lem_2826 x y ▸ ConvexMeasureNs1758.matrix_linear_le_lem_660 s z y x⟩

private theorem cont_sqrt_le_lem : Continuous (FilteredRingGrading.propIndicator : ConvexMeasureNs1758 Λ M → ConvexMeasureNs1422 Λ M) := cont_prop_lem_16 1 fun x y => by
  rw [← FilteredRingGrading.tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg, one_mul]

private theorem convex_measure_le_of_cont_lem_8 {F G : ConvexMeasureNs1758 Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ x f (c : CoreArithmeticNs2430 M), c.convexMeasureDef_74 Λ f = FilteredRingGrading.propIndicator x → F x ≤ G x) (x : ConvexMeasureNs1758 Λ M) : F x ≤ G x := by
  refine (isClosed_le hF hG).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, 𝔟, -, fin, -, sum_ne_zero_of_abs_lem, -⟩ := ConvexMeasureNs1758.convex_measure_exists_lem_326 x x (half_pos hε)
  exact ⟨_, h _ f _ (convex_measure_eq_lem_1582 𝔟 fin f), sum_ne_zero_of_abs_lem.trans_lt (half_lt_self hε)⟩

theorem convex_measure_le_lem_1808 : tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator x) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z) ≤ ConvexMeasureNs1758.convex_measure_le_lem_46 s z x := by
  refine convex_measure_le_of_cont_lem_8 (cont_eq_lem_206.comp (cont_sqrt_le_lem.prodMk continuous_const)) (cont_eq_lem_146 s z)
    (fun x f c e => ?_) x
  have := abs_le_lem_2318 (Λ := Λ) c f s 0 z
  rwa [e, convex_measure_eq_lem_2438, convex_measure_eq_lem_2130, convex_measure_eq_lem_2130, ConvexMeasureNs1758.matrix_linear_eq_zero_lem_292, zero_add, convex_measure_eq_lem_500] at this

theorem convex_measure_le_lem_3766 : ConvexMeasureNs1758.convex_measure_le_lem_46 s z x ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (x.1 s)) z := by
  have fib : ∀ x : ConvexMeasureNs1758 Λ M, ConvexMeasureNs1422.convex_measure_eq_lem_120 (FilteredRingGrading.propIndicator x) s = FilteredRingGrading.propIndicator (x.1 s) := fun x => FilteredRingGrading.convex_measure_eq_lem_568 ..
  have cont : Continuous fun x : ConvexMeasureNs1758 Λ M => ConvexMeasureNs1422.convex_measure_eq_lem_120 (FilteredRingGrading.propIndicator x) s :=
    (FilteredRingGrading.convex_measure_eq_lem_5148 (ConvexMeasureNs1758.ev s) (ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 s) (ConvexMeasureNs1758.convex_measure_eq_lem_468 s)).continuous.comp cont_sqrt_le_lem
  rw [← fib]
  refine convex_measure_le_of_cont_lem_8 (cont_eq_lem_146 s z) (cont_eq_lem_206.comp (cont.prodMk continuous_const)) (fun x f c e => ?_) x
  have := convex_measure_le_lem_3824 (Λ := Λ) c f s z
  rwa [e, convex_measure_eq_lem_2130, convex_measure_eq_lem_500] at this

theorem convex_measure_le_lem_1068 : ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - ConvexMeasureNs1758.convex_measure_le_lem_46 s z' x ≤ dist z z' * norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator x) := by
  refine convex_measure_le_of_cont_lem_8 ((cont_eq_lem_146 s z).sub (cont_eq_lem_146 s z'))
    ((cont_sqrt_le_lem.dist continuous_const).const_mul _) (fun x f c e => ?_) x
  have := convex_measure_le_lem_3944 (Λ := Λ) c f s z z'
  rwa [e, convex_measure_eq_lem_2130, convex_measure_eq_lem_2130] at this
end Density

theorem measurable_eq_of_cont_lem_6 : Continuous fun z : M.F => ConvexMeasureNs1758.convex_measure_le_lem_46 s z x := by
  refine (LipschitzWith.of_le_add_mul' (norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator x)) fun z z' => ?_).continuous
  linarith [convex_measure_le_lem_1068 s z z' x]

theorem integrable_measurable_eq_lem_6 : Measurable fun a => ConvexMeasureNs1758.convex_measure_le_lem_46 s z (ξ.step a) := by
  have convex_measure_eq_lem_368 : ∀ {y y' : M.F}, y ≤ y' → Measurable fun a => ConvexMeasureNs1758.convex_measure_le_lem_46 s y' (ξ.step a) - ConvexMeasureNs1758.convex_measure_le_lem_46 s y (ξ.step a) :=
    fun h => Antitone.measurable fun a b hab => by linarith [ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (ξ.anti hab) h]
  simpa [ConvexMeasureNs1758.matrix_linear_eq_zero_lem_292] using (convex_measure_eq_lem_368 (le_sup_right : 0 ≤ z ⊔ 0)).fun_sub (convex_measure_eq_lem_368 (le_sup_left : z ≤ z ⊔ 0))

theorem integrable_abs_le_lem_4 : Integrable (FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z) ξ) := by
  refine FilteredRingGrading.integrable_prop_of_measurable_lem (integrable_measurable_eq_lem_6 ξ s z) ?_ ?_
    fun a => ⟨convex_measure_le_lem_1808 s z _, convex_measure_le_lem_3766 s z _⟩
  · simpa only [convex_measure_eq_zero_lem_480, ConvexMeasureNs1422.IsAbelianHeightsLePred24, FilteredRingGrading.convex_measure_eq_lem_2214] using FilteredRingGrading.integrable_le_lem_10 ξ (ConvexMeasureNs1422.IsAbelianHeightsLePred24 Λ z)
  · simpa only [convex_measure_eq_zero_lem_480] using! FilteredRingGrading.integrable_le_lem_10 (ξ.convex_measure_eq_lem_120 s) z

private theorem abs_le_lem_2220 {z₁ z z₂ : M.F} (h₁ : z₁ ≤ z) (h₂ : z ≤ z₂) (a : ℝ) :
    |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z) ξ a| ≤ |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z₁) ξ a| + |FilteredRingGrading.IsIntegrableIntegralLePred (ConvexMeasureNs1758.convex_measure_le_lem_46 s z₂) ξ a| := by
  simp only [FilteredRingGrading.IsIntegrableIntegralLePred]
  split_ifs
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      |>.trans_eq (add_comm _ _)
    · linarith [ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (le_top : ξ.step a ≤ ⊤) h₂]
    · linarith [ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (le_top : ξ.step a ≤ ⊤) h₁]
  · refine (abs_le_max_abs_abs ?_ ?_).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
    · simpa only [convex_measure_eq_zero_lem_316] using ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (bot_le : ⊥ ≤ ξ.step a) h₁
    · simpa only [convex_measure_eq_zero_lem_316] using ConvexMeasureNs1758.matrix_linear_le_lem_1258 s (bot_le : ⊥ ≤ ξ.step a) h₂

theorem tendsto_eq_lem_314 : Tendsto (fun A : ℝ≥0 => ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) ξ) atTop (𝓝 (ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ)) := by
  simp only [ConvexMeasureNs1422.convex_measure_le_lem_46, FilteredRingGrading.integral_eq_zero_of_integrable_lem (integrable_abs_le_lem_4 ξ s _)]
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun A => (integrable_abs_le_lem_4 ξ s _).aestronglyMeasurable)
    (.of_forall fun A => .of_forall fun a => abs_le_lem_2220 ξ s (z.abs_lt_lem_546 A).1 (z.abs_lt_lem_546 A).2 a)
    ((integrable_abs_le_lem_4 ξ s _).abs.add (integrable_abs_le_lem_4 ξ s _).abs) (.of_forall fun a => ?_)
  have lim : ∀ x : ConvexMeasureNs1758 Λ M, Tendsto (fun A : ℝ≥0 => ConvexMeasureNs1758.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) x) atTop (𝓝 (ConvexMeasureNs1758.convex_measure_le_lem_46 s z x)) := fun x =>
    ((measurable_eq_of_cont_lem_6 s x).tendsto z).comp z.tendsto_abs_integral_eq_lem
  simp only [FilteredRingGrading.IsIntegrableIntegralLePred]
  split_ifs
  exacts [(lim _).sub (lim _), (lim _).sub_const 0]

private theorem abs_le_lem_272 {R : ℝ} (hz : z.ConvexMeasureNs78 R) (x y : ConvexMeasureNs1758 Λ M) (h : y ≤ x) :
    |ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - ConvexMeasureNs1758.convex_measure_le_lem_46 s z y| ≤ R * (val x - val y) := by
  have const : ∀ c (x : ConvexMeasureNs1758 Λ M), ConvexMeasureNs1758.convex_measure_le_lem_46 s (FilteredRingGrading.const c : M.F) x = c * val x := fun c x => by
    rw [← FilteredRingGrading.convex_measure_eq_lem_6068, ConvexMeasureNs1758.matrix_linear_eq_lem_2216, ConvexMeasureNs1758.matrix_linear_eq_zero_lem_292, zero_add]
  have low := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s h (z := FilteredRingGrading.const (-R)) (z' := z) fun a => by
    rw [FilteredRingGrading.convex_measure_le_lem_3048]
    split_ifs with ha
    exacts [(hz.low a ha).ge, bot_le]
  have high := ConvexMeasureNs1758.matrix_linear_le_lem_1258 s h (z := z) (z' := FilteredRingGrading.const R) fun a => by
    rw [FilteredRingGrading.convex_measure_le_lem_3048]
    split_ifs with ha
    exacts [le_top, (hz.high a (not_le.1 ha)).le]
  rw [const, const] at low high
  rw [abs_le]
  constructor <;> linarith

theorem cont_eq_lem_136 (A : ℝ≥0) : Continuous (ConvexMeasureNs1422.convex_measure_le_lem_46 s (z.convex_measure_le_lem_8 A) : ConvexMeasureNs1422 Λ M → ℝ) := by
  refine (LipschitzWith.of_le_add_mul' (A * √(mass_2 (ConvexMeasureNs1758 Λ M))) fun ξ η => ?_).continuous
  exact sub_le_iff_le_add'.1 (FilteredRingGrading.convex_measure_le_of_integrable_lem_4 A.coe_nonneg
    (convex_measure_le_of_abs_lem_26 (abs_le_lem_272 s _ (z.convex_measure_prop_lem_1338 A))) (integrable_abs_le_lem_4 ξ s _) (integrable_abs_le_lem_4 η s _))

end ConvexMeasureNs166
end ConvexMeasureNs2026
end PlacedTensorLiouville
