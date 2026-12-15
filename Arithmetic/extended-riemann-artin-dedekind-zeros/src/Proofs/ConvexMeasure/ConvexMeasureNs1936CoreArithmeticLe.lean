module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1936
open CoreArithmeticNs3666 ConvexMeasureNs2062 FilteredRingGrading
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L']

private theorem core_arithmetic_le_lem_334 {x y : FilteredRingGrading L} {x' y' : FilteredRingGrading L'} {R δ : ℝ} (hx : x.ConvexMeasureNs78 R) (hy : y.ConvexMeasureNs78 R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    coeffAbsSumDef x y r ≤ coeffAbsSumDef x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have out : ∀ a, a ∉ Ioc (-R) R → x.step a ≤ y.step (a - r) := fun a ha => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hy.low (a - r) (by linarith)]
      exact le_top
    · rw [hx.high a (not_le.1 fun h₂ => ha ⟨h₁, h₂⟩)]
      exact bot_le
  rcases le_or_gt r (2 * R) with hr' | hr'
  · rw [indicator_of_mem (mem_Ioc.2 ⟨hr, hr'⟩)]
    have hi : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    calc coeffAbsSumDef x y r ≤ ∫ a, (rel (x'.step a) (y'.step (a - r)) + (Ioc (-R) R).indicator (fun _ => δ) a) := by
          refine integral_mono_of_nonneg (.of_forall fun a => convex_measure_le_lem_3808 _ _)
            ((integrable_integral_eq_lem_6 x' y' r hr.le).add hi) (.of_forall fun a => ?_)
          dsimp only
          by_cases ha : a ∈ Ioc (-R) R
          · rw [indicator_of_mem ha]
            exact h a (a - r)
          · rw [indicator_of_notMem ha, add_zero, convex_measure_eq_zero_lem_766 (out a ha)]
            exact convex_measure_le_lem_3808 _ _
      _ = coeffAbsSumDef x' y' r + 2 * R * δ := by
          rw [integral_add (integrable_integral_eq_lem_6 x' y' r hr.le) hi,
            integral_indicator_const _ measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
          unfold FilteredRingGrading.coeffAbsSumDef
          ring
  · rw [indicator_of_notMem fun h' => h'.2.not_gt hr', add_zero]
    have z : coeffAbsSumDef x y r = 0 := integral_eq_zero_of_ae (.of_forall fun a => convex_measure_eq_zero_lem_766 (by
      by_cases ha : a ∈ Ioc (-R) R
      · rw [hy.low (a - r) (by linarith [ha.2])]
        exact le_top
      · exact out a ha))
    rw [z]
    exact convex_measure_le_lem_4006 _ _ _

private theorem integral_le_lem_92 {x y : FilteredRingGrading L} {x' y' : FilteredRingGrading L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.ConvexMeasureNs78 R)
    (hy : y.ConvexMeasureNs78 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, coeffAbsSumDef x y r ≤ (∫ r in Ioi 0, coeffAbsSumDef x' y' r) + 4 * R ^ 2 * δ := by
  have hi : Integrable ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  calc ∫ r in Ioi 0, coeffAbsSumDef x y r
      ≤ ∫ r in Ioi 0, (coeffAbsSumDef x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r) :=
        setIntegral_mono_on (integrable_eq_lem_38 x y) ((integrable_eq_lem_38 x' y').add hi.integrableOn)
          measurableSet_Ioi fun r hr => core_arithmetic_le_lem_334 hx hy h (mem_Ioi.1 hr)
    _ = (∫ r in Ioi 0, coeffAbsSumDef x' y' r) + 4 * R ^ 2 * δ := by
        rw [integral_add (integrable_eq_lem_38 x' y') hi.integrableOn,
          integral_indicator_const _ measurableSet_Ioc,
          measureReal_restrict_apply measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self,
          Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
        ring

private theorem integral_eq_lem_100 {M : Type*} [CoreArithmeticExtendNs4 M] (x y : FilteredRingGrading M) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, coeffAbsSumDef x y r) + ∫ r in Ioi 0, coeffAbsSumDef y x r) := by
  rw [integral_eq_lem_128, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (convex_measure_le_lem_4006 _ _ _) (convex_measure_le_lem_4006 _ _ _))),
    integral_add (integrable_eq_lem_38 x y) (integrable_eq_lem_38 y x)]

theorem convex_measure_le_lem_740 {x y : FilteredRingGrading L} {x' y' : FilteredRingGrading L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.ConvexMeasureNs78 R)
    (hy : y.ConvexMeasureNs78 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [integral_eq_lem_100, integral_eq_lem_100]
  linarith [integral_le_lem_92 hR hx hy h, integral_le_lem_92 hR hy hx h']

theorem convex_measure_le_lem_2552 (O S T : L) : rel S T ≤ rel (zmodMatrixDef O ⊤ S) (zmodMatrixDef O ⊤ T) + val O := by
  have e : rel (zmodMatrixDef O ⊤ S) (zmodMatrixDef O ⊤ T) = val (S ⊓ ⊤ ⊔ O) - val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) := by
    rw [ConvexMeasureNs2062.rel, CoreArithmeticExtendNs4.convex_measure_eq_lem_496, CoreArithmeticExtendNs4.convex_measure_eq_lem_496, sub_sub_sub_cancel_right]; rfl
  have k := convex_measure_eq_zero_lem_872 (S ⊔ O) (T ⊔ O)
  rw [ConvexMeasureNs2062.rel] at k
  rw [e, inf_top_eq, inf_top_eq, convex_measure_eq_zero_lem_872 S T]
  have m₁ : val (S ⊔ T) ≤ val (S ⊔ O ⊔ (T ⊔ O)) :=
    ConvexMeasureNs2062.convex_measure_le_lem_2072 (sup_le_sup le_sup_left le_sup_left)
  linarith [ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 T O, CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (T ⊓ O)]

theorem convex_measure_le_lem_636 (x y : FilteredRingGrading L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (tensor_liouville_le_lem_2 O ⊤ x) (tensor_liouville_le_lem_2 O ⊤ y) + ε := by
  obtain ⟨n, hxn, h_step_hyp_18182⟩ : ∃ n : ℕ, dist x (x.convex_measure_le_lem_8 n) < ε / 8 ∧ dist y (y.convex_measure_le_lem_8 n) < ε / 8 :=
    (((tendsto_abs_integral_eq_lem_2 x).eventually (gt_mem_nhds (by positivity))).and
      ((tendsto_abs_integral_eq_lem_2 y).eventually (gt_mem_nhds (by positivity)))).exists
  set R : ℝ := ((n : ℝ≥0) : ℝ) with h_eq_hyp_7114
  have hR : 0 ≤ R := NNReal.coe_nonneg _
  set η : ℝ := ε / (16 * (R + 1)) with hη
  refine ⟨η ^ 2, by positivity, fun O hO => ?_⟩
  have key := convex_measure_le_lem_740 (x' := tensor_liouville_le_lem_2 O ⊤ (x.convex_measure_le_lem_8 n)) (y' := tensor_liouville_le_lem_2 O ⊤ (y.convex_measure_le_lem_8 n)) hR
    (convex_measure_prop_lem_1338 x n) (convex_measure_prop_lem_1338 y n) (fun a b => convex_measure_le_lem_2552 O _ _)
    (fun a b => convex_measure_le_lem_2552 O _ _)
  have h_le_hyp_5690 : R * η ≤ ε / 16 := by
    rw [hη, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have small : 16 * R ^ 2 * val O ≤ (ε / 4) ^ 2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h_le_hyp_5690 2, mul_le_mul_of_nonneg_left hO (sq_nonneg R)]
  have hc : dist (x.convex_measure_le_lem_8 n) (y.convex_measure_le_lem_8 n) ≤ dist (tensor_liouville_le_lem_2 O ⊤ (x.convex_measure_le_lem_8 n)) (tensor_liouville_le_lem_2 O ⊤ (y.convex_measure_le_lem_8 n)) + ε / 4 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_nonneg (dist_nonneg (x := tensor_liouville_le_lem_2 O ⊤ (x.convex_measure_le_lem_8 n)) (y := tensor_liouville_le_lem_2 O ⊤ (y.convex_measure_le_lem_8 n))) hε.le]
  have lx : dist (tensor_liouville_le_lem_2 O ⊤ x) (tensor_liouville_le_lem_2 O ⊤ (x.convex_measure_le_lem_8 n)) ≤ dist x (x.convex_measure_le_lem_8 n) := by
    simpa using (convex_measure_le_lem_3776 O ⊤).dist_le_mul x (x.convex_measure_le_lem_8 n)
  have ly : dist (tensor_liouville_le_lem_2 O ⊤ y) (tensor_liouville_le_lem_2 O ⊤ (y.convex_measure_le_lem_8 n)) ≤ dist y (y.convex_measure_le_lem_8 n) := by
    simpa using (convex_measure_le_lem_3776 O ⊤).dist_le_mul y (y.convex_measure_le_lem_8 n)
  linarith [dist_triangle4 x (x.convex_measure_le_lem_8 n) (y.convex_measure_le_lem_8 n) y, dist_comm y (y.convex_measure_le_lem_8 n),
    dist_triangle4 (tensor_liouville_le_lem_2 O ⊤ (x.convex_measure_le_lem_8 n)) (tensor_liouville_le_lem_2 O ⊤ x) (tensor_liouville_le_lem_2 O ⊤ y) (tensor_liouville_le_lem_2 O ⊤ (y.convex_measure_le_lem_8 n)),
    dist_comm (tensor_liouville_le_lem_2 O ⊤ (x.convex_measure_le_lem_8 n)) (tensor_liouville_le_lem_2 O ⊤ x)]

theorem convex_measure_le_lem_790 {X Y : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MetricSpace Y] [CoreArithmeticNs3666 Y]
    [CoreArithmeticNs176 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have det_eq_lem_278 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : dist (f (CoreArithmeticNs176.mid x y)) (f x) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [dist_comm, CoreArithmeticNs176.mid, CoreArithmeticNs176.convex_measure_mem_lem_296 x y det_eq_lem_278]; ring))
  have hy : dist (f (CoreArithmeticNs176.mid x y)) (f y) ≤ dist x y / 2 := (hf _ _).trans (le_of_eq (by
    rw [CoreArithmeticNs176.mid, CoreArithmeticNs176.convex_measure_eq_lem_434 x y det_eq_lem_278]; ring))
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 (f x) (f y) (f (CoreArithmeticNs176.mid x y))
  have e : f (x ⊞₂ y) = (2 : ℝ≥0) • f (CoreArithmeticNs176.mid x y) := hs 2 _
  rw [e, show f x ⊞₂ f y = (2 : ℝ≥0) • CoreArithmeticNs176.mid (f x) (f y) from rfl, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
  push_cast
  nlinarith [pow_le_pow_left₀ dist_nonneg hx 2, pow_le_pow_left₀ dist_nonneg hy 2]

end PlacedTensorLiouville.ConvexMeasureNs1936
