module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1936
open CoreArithmeticNs3666 ConvexMeasureNs2062 FilteredRingGrading
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L']

private theorem convex_measure_le_lem_3210 {x y : FilteredRingGrading L} {x' y' : FilteredRingGrading L'} {R δ : ℝ} (hx : x.ConvexMeasureNs78 R) (hy : y.ConvexMeasureNs78 R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    coeffAbsSumDef x y r ≤ coeffAbsSumDef x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => convex_measure_eq_zero_lem_766 ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    convex_measure_eq_zero_lem_766 (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, coeffAbsSumDef, coeffAbsSumDef,
      ← integral_add (integrable_integral_eq_lem_6 x' y' r hr.le) int]
    refine integral_mono (integrable_integral_eq_lem_6 x y r hr.le) ((integrable_integral_eq_lem_6 x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using convex_measure_le_lem_3808 _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (integrable_integral_eq_lem_6 x y r hr.le) (integrable_integral_eq_lem_6 x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using convex_measure_le_lem_3808 _ _

private theorem integral_le_lem_92 {x y : FilteredRingGrading L} {x' y' : FilteredRingGrading L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.ConvexMeasureNs78 R)
    (hy : y.ConvexMeasureNs78 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, coeffAbsSumDef x y r ≤ (∫ r in Ioi 0, coeffAbsSumDef x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrable_eq_lem_38 x' y') int]
  exact setIntegral_mono_on (integrable_eq_lem_38 x y) ((integrable_eq_lem_38 x' y').add int) measurableSet_Ioi
    fun r hr => convex_measure_le_lem_3210 hx hy h hr

private theorem integral_eq_lem_100 (x y : FilteredRingGrading L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, coeffAbsSumDef x y r) + ∫ r in Ioi 0, coeffAbsSumDef y x r) := by
  have nonneg : ∀ x y : FilteredRingGrading L, 0 ≤ ∫ r in Ioi 0, coeffAbsSumDef x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => convex_measure_le_lem_3808 _ _
  rw [integral_eq_lem_128, integral_add (integrable_eq_lem_38 x y) (integrable_eq_lem_38 y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem convex_measure_le_lem_740 {x y : FilteredRingGrading L} {x' y' : FilteredRingGrading L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.ConvexMeasureNs78 R)
    (hy : y.ConvexMeasureNs78 R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [integral_eq_lem_100, integral_eq_lem_100]
  linarith [integral_le_lem_92 hR hx hy h, integral_le_lem_92 hR hy hx h']

theorem convex_measure_le_lem_2552 (O S T : L) : rel S T ≤ rel (zmodMatrixDef O ⊤ S) (zmodMatrixDef O ⊤ T) + val O := by
  have e : rel (zmodMatrixDef O ⊤ S) (zmodMatrixDef O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := convex_measure_le_lem_2974 S (T ⊔ O) T
  have h₂ := convex_measure_le_lem_2076 (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := convex_measure_le_lem_306 T O T
  have h₄ := CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (O ⊓ T)
  rw [convex_measure_eq_zero_lem_766 le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem convex_measure_le_lem_636 (x y : FilteredRingGrading L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (tensor_liouville_le_lem_2 O ⊤ x) (tensor_liouville_le_lem_2 O ⊤ y) + ε := by
  have sum_ne_zero_of_abs_lem : ∀ z : FilteredRingGrading L, ∀ᶠ R : ℝ≥0 in atTop, dist (convex_measure_le_lem_8 R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (tendsto_abs_integral_eq_lem z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((sum_ne_zero_of_abs_lem x).and (sum_ne_zero_of_abs_lem y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [CoreArithmeticExtendNs4.convex_measure_le_lem_4022 O]
  have sq := convex_measure_le_lem_740 (x' := tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R x)) (y' := tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R y)) R.coe_nonneg
    (convex_measure_prop_lem_1338 x R) (convex_measure_prop_lem_1338 y R) (fun _ _ => convex_measure_le_lem_2552 O _ _) fun _ _ => convex_measure_le_lem_2552 O _ _
  have bounded : dist (convex_measure_le_lem_8 R x) (convex_measure_le_lem_8 R y) ≤ dist (tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R x)) (tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R x)) (y := tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R y))) hε.le
    linarith [add_sq (dist (tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R x)) (tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R y))) (ε / 5)]
  have IsSumZmodLePred8 : ∀ z z' : FilteredRingGrading L, dist (tensor_liouville_le_lem_2 O ⊤ z) (tensor_liouville_le_lem_2 O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (convex_measure_le_lem_3776 O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (convex_measure_le_lem_8 R x) (convex_measure_le_lem_8 R y) y
  have h₂ := dist_triangle4 (tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R x)) (tensor_liouville_le_lem_2 O ⊤ x) (tensor_liouville_le_lem_2 O ⊤ y) (tensor_liouville_le_lem_2 O ⊤ (convex_measure_le_lem_8 R y))
  have h₃ := IsSumZmodLePred8 y (convex_measure_le_lem_8 R y)
  rw [dist_comm x (convex_measure_le_lem_8 R x)] at h₁
  rw [dist_comm y (convex_measure_le_lem_8 R y)] at h₃
  linarith [IsSumZmodLePred8 (convex_measure_le_lem_8 R x) x]

theorem convex_measure_le_lem_790 {X Y : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [MetricSpace Y] [CoreArithmeticNs3666 Y]
    [CoreArithmeticNs176 Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have det_eq_lem_278 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (CoreArithmeticNs176.convex_measure_mem_lem_296 x y det_eq_lem_278))
  have h₂ := (hf _ _).trans_eq (CoreArithmeticNs176.convex_measure_eq_lem_434 x y det_eq_lem_278)
  have cn := CoreArithmeticNs176.tendsto_le_lem_12 (f x) (f y) (f (CoreArithmeticNs176.polynomial_rings_eq_lem_2166 x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs176.mid, NNReal.coe_ofNat]
  nlinarith

end PlacedTensorLiouville.ConvexMeasureNs1936
