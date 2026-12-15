module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart25

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L] {x x' n n' y : FilteredRingGrading L} {S T : L}

theorem ConvexMeasureShiftNs.convex_measure_prop_lem_1792 (hx : ConvexMeasureShiftNs x x') (hn : ConvexMeasureShiftNs n n') (h : WittSubspacePointsNs4 n n' x) (h' : WittSubspacePointsNs4 n n' x') :
    WittSubspacePointsNs4 x x' n ∧ WittSubspacePointsNs4 x x' n' := by
  rw [hn.polynomial_rings_iff_lem_330, convex_measure_eq_lem_500 x, convex_measure_eq_lem_500 x] at h
  rw [hn.polynomial_rings_iff_lem_330, convex_measure_eq_lem_500 x', convex_measure_eq_lem_500 x'] at h'
  rw [hx.polynomial_rings_iff_lem_330, hx.polynomial_rings_iff_lem_330]
  constructor <;> linarith [hx.convex_measure_iff_lem_230 n, hx.convex_measure_iff_lem_230 n']

theorem ConvexMeasureShiftNs.convex_measure_prop_lem_1740 (h : ConvexMeasureShiftNs x x') (hS : ConvexMeasureShiftNs2 x x' S) (hT : ConvexMeasureShiftNs2 x x' T) :
    ConvexMeasureShiftNs2 x x' (S ⊔ T) ∧ ConvexMeasureShiftNs2 x x' (S ⊓ T) := by
  unfold ConvexMeasureShiftNs2 at *
  constructor <;> linarith [h.convex_measure_iff_lem_230 (propIndicator (S ⊔ T)), h.convex_measure_iff_lem_230 (propIndicator (S ⊓ T)), convex_measure_le_lem_316 x S T,
    convex_measure_le_lem_316 x' S T]

theorem convex_measure_eq_zero_lem_850 (x x' : FilteredRingGrading L) : ConvexMeasureShiftNs2 x x' ⊥ := by simp [ConvexMeasureShiftNs2, convex_measure_eq_zero_lem_478]

theorem ConvexMeasureShiftNs.convex_measure_eq_zero_lem_692 (h : ConvexMeasureShiftNs x x') : x.integrable_integral_eq_of_tendsto_lem + x'.integrable_integral_eq_of_tendsto_lem = 0 := by rw [← convex_measure_eq_lem_1062, h, convex_measure_eq_zero_lem_854]

theorem ConvexMeasureShiftNs.convex_measure_mem_lem_476 (h : ConvexMeasureShiftNs x x') : ConvexMeasureShiftNs2 x x' ⊤ := by
  simpa [ConvexMeasureShiftNs2, abs_eq_zero_lem_96, convex_measure_eq_lem_1096] using h.convex_measure_eq_zero_lem_692

theorem ConvexMeasureShiftNs.convex_measure_prop_lem_810 (h : ConvexMeasureShiftNs x x') {J : Type*} (s : Finset J) {A : J → L}
    (hA : ∀ j ∈ s, ConvexMeasureShiftNs2 x x' (A j)) : ConvexMeasureShiftNs2 x x' (s.sup A) :=
  Finset.sup_induction (convex_measure_eq_zero_lem_850 x x') (fun _ a _ b => (h.convex_measure_prop_lem_1740 a b).1) hA

theorem ConvexMeasureShiftNs2.smul (h : ConvexMeasureShiftNs2 x x' S) (c : ℝ≥0) : ConvexMeasureShiftNs2 (c • x) (c • x') S := by
  rw [ConvexMeasureShiftNs2, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, h, mul_zero]

theorem ConvexMeasureShiftNs.convex_measure_lt_lem_90 (h : ConvexMeasureShiftNs x x') (h' : ConvexMeasureShiftNs x y) (hy : WittSubspacePointsNs4 x x' y) : y = x' :=
  h.witt_subspace_prop_lem_2 hy h.convex_measure_eq_lem_1652 (Eq.trans h'.symm (Eq.symm h.symm))

theorem ConvexMeasureShiftNs.convex_measure_eq_lem_2732 (h : ConvexMeasureShiftNs x x') {a b : ℝ} (hab : 0 < a + b) : x.step a ⊓ x'.step b = ⊥ := by
  have := convex_measure_le_lem_2472 x x' a b
  rwa [h, convex_measure_eq_lem_136, convex_measure_le_lem_886 hab, le_bot_iff] at this

theorem abs_eq_lem_1090 (h : ∀ a b, 0 < a + b → x.step a ⊓ x'.step b = ⊥) (hm : 0 ≤ x.integrable_integral_eq_of_tendsto_lem + x'.integrable_integral_eq_of_tendsto_lem) : ConvexMeasureShiftNs x x' := by
  refine convex_measure_eq_lem_494 (fun a b => ?_) (by rwa [convex_measure_eq_zero_lem_854])
  rcases le_or_gt (a + b) 0 with hab | hab
  · rw [convex_measure_eq_lem_136, convex_measure_lt_lem_302 hab]; exact le_top
  · rw [h a b hab]; exact bot_le

theorem ConvexMeasureShiftNs.convex_measure_eq_lem_126 (h : ConvexMeasureShiftNs x x') (c : ℝ) : ConvexMeasureShiftNs (x.convex_measure_eq_lem_126 c) (x'.convex_measure_eq_lem_126 (-c)) :=
  abs_eq_lem_1090 (fun a b hab => h.convex_measure_eq_lem_2732 (by linarith))
    (by rw [convex_measure_eq_zero_lem_802, convex_measure_eq_zero_lem_802]; linarith [h.convex_measure_eq_zero_lem_692])

theorem ConvexMeasureShiftNs.convex_measure_eq_lem_124 (hx : ConvexMeasureShiftNs x x') (hn : ConvexMeasureShiftNs n n') (h : WittSubspacePointsNs4 n n' x') (h' : WittSubspacePointsNs4 x x' n) :
    dist x' n' = dist x n := by
  rw [hn.polynomial_rings_iff_lem_330] at h
  rw [hx.polynomial_rings_iff_lem_330, convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n] at h'
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, abs_le_lem_16, abs_le_lem_16, (convex_measure_eq_lem_916 hx).1, (convex_measure_eq_lem_916 hn).1]
  linarith

theorem convex_measure_lt_lem_384 {c : ℝ≥0} (hc : c ≠ 0) (A : ℝ≥0) (x : FilteredRingGrading L) : (c • x).convex_measure_le_lem_8 (c * A) = c • x.convex_measure_le_lem_8 A := by
  have hc' : (0 : ℝ) < c := by positivity
  ext a
  rw [convex_measure_le_lem_2954, convex_measure_eq_lem_7182 hc, convex_measure_eq_lem_7182 hc, convex_measure_le_lem_2954]
  refine if_congr ?_ rfl (if_congr ?_ rfl rfl) <;> rw [div_le_iff₀' hc', NNReal.coe_mul]
  rw [mul_neg]

theorem convex_measure_le_lem_4082 {R η : ℝ} (hR : 0 ≤ R) (hx : ConvexMeasureNs78 x R) (hy : ConvexMeasureNs78 y R)
    (h : ∀ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ η) : dist x y ≤ 2 * R * √η := by
  have hη : 0 ≤ η := (convex_measure_le_lem_3026 _ _).trans (h 0)
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (complex_analytic_eq_lem_698 x y) := (integrable_eq_lem_210 x y).sub (integrable_eq_lem_126 x y)
  have convex_measure_eq_lem_2568 : Integrable (fun p : ℝ × ℝ => p.2 - p.1) (complex_analytic_eq_lem_698 x y) := (integrable_eq_lem_126 x y).sub (integrable_eq_lem_210 x y)
  have swap : ∫ p, max (p.2 - p.1) 0 ∂complex_analytic_eq_lem_698 x y = ∫ a, rel (y.step a) (x.step a) := by
    rw [← integral_eq_lem_412, measurable_tendsto_mono_eq_lem x y, integral_map measurable_swap.aemeasurable (by fun_prop)]
    rfl
  have abs : ∫ p, |p.1 - p.2| ∂complex_analytic_eq_lem_698 x y = ∫ a, convexMeasureDef_34 (x.step a) (y.step a) := by
    simp only [convex_measure_le_lem_906]
    rw [integral_add (integrable_eq_lem_178 x y) (integrable_eq_lem_178 y x), ← swap, ← integral_eq_lem_412,
      ← integral_add int.pos_part convex_measure_eq_lem_2568.pos_part]
    congr 1
    ext p
    rw [← neg_sub p.1 p.2, max_zero_add_max_neg_zero_eq_abs_self]
  have bound : ∫ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ 2 * R * η := by
    have e : ∫ a, (Ioc (-R) R).indicator (fun _ => η) a = 2 * R * η := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith),
        smul_eq_mul]
      ring
    rw [← e]
    refine integral_mono_of_nonneg (ae_of_all _ fun a => convex_measure_le_lem_3026 _ _)
      ((integrable_indicator_iff measurableSet_Ioc).2 (by simp)) (ae_of_all _ fun a => ?_)
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a
    · simp only [indicator_of_notMem ha]
      rcases not_and_or.1 ha with l | l
      · rw [hx.low a (not_lt.1 l), hy.low a (not_lt.1 l), convex_measure_eq_zero_lem_548]
      · rw [hx.high a (not_le.1 l), hy.high a (not_le.1 l), convex_measure_eq_zero_lem_548]
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ((abs_integral_le_lem_4 hx hy).1.trans ?_)
  rw [abs, mul_pow, Real.sq_sqrt hη, sq, mul_assoc (2 * R)]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem convex_measure_le_lem_416 {η : ℝ} (h : ∀ a, convexMeasureDef_34 (x.step a) (y.step a) ≤ η) (A : ℝ≥0) :
    dist x y ≤ dist x (x.convex_measure_le_lem_8 A) + dist y (y.convex_measure_le_lem_8 A) + 2 * A * √η := by
  have sum_ne_zero_of_abs_lem : dist (x.convex_measure_le_lem_8 A) (y.convex_measure_le_lem_8 A) ≤ 2 * A * √η :=
    convex_measure_le_lem_4082 A.2 (convex_measure_prop_lem_1338 x A) (convex_measure_prop_lem_1338 y A) fun a => by
      rw [convex_measure_le_lem_2954, convex_measure_le_lem_2954]
      split_ifs
      exacts [(convex_measure_eq_zero_lem_548 _).trans_le ((convex_measure_le_lem_3026 _ _).trans (h a)), h a,
        (convex_measure_eq_zero_lem_548 _).trans_le ((convex_measure_le_lem_3026 _ _).trans (h a))]
  linarith [dist_triangle4 x (x.convex_measure_le_lem_8 A) (y.convex_measure_le_lem_8 A) y, dist_comm y (y.convex_measure_le_lem_8 A)]

theorem convex_measure_eq_lem_3606 {L' : Type*} [CoreArithmeticExtendNs4 L'] {y : FilteredRingGrading L'} (h : x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2) (A : ℝ≥0) :
    dist x (x.convex_measure_le_lem_8 A) = dist y (y.convex_measure_le_lem_8 A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, measurable_abs_integral_le_lem_2, measurable_abs_integral_le_lem_2, h]

section Map
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

theorem convex_measure_eq_lem_2762 {V : FilteredRingGrading L} (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht V) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 V y) (a : ℝ) :
    tensorLiouvilleDef_126 (propIndicator (f (V.step a))) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = tensorLiouvilleDef_126 (propIndicator (V.step a)) y := by
  rw [← convex_measure_eq_lem_466 f core_arithmetic_eq_lem_15176 ht, integral_le_lem_42, integral_le_lem_42, convex_measure_eq_lem_1730 f core_arithmetic_eq_lem_15176 ht h]

theorem convex_measure_eq_lem_2352 {V : FilteredRingGrading L} (h : tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht V) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) ≤ tensorLiouvilleDef_126 V y)
    (hx : ∀ a, x.step a = ⊤ ∨ x.step a = ⊥ ∨ ∃ b, x.step a = V.step b) :
    tensorLiouvilleDef_126 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = tensorLiouvilleDef_126 x y := by
  rw [integrable_integral_le_lem_6, integrable_integral_le_lem_6 x y, convex_measure_eq_lem_2214]
  congr 1
  ext a
  congr 1
  rcases hx a with e | e | ⟨b, e⟩ <;> rw [convex_measure_eq_lem_466, e]
  · rw [ht, abs_eq_zero_lem_96, abs_eq_zero_lem_96, convex_measure_eq_lem_1096, convex_measure_eq_lem_1096, convex_measure_eq_lem_2214]
  · rw [convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176, convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578]
  · exact convex_measure_eq_lem_2762 f core_arithmetic_eq_lem_15176 ht h b
end Map

end FilteredRingGrading
end PlacedTensorLiouville
