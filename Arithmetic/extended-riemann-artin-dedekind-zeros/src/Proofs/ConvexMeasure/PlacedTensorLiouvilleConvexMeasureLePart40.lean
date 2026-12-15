module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1130Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMapConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville
namespace FilteredRingGrading
open CoreArithmeticNs3666 ConvexMeasureNs2062
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_3110 (x y : FilteredRingGrading L) (a : ℝ) {r : ℝ} (hr : 0 < r) :
    val (x.step a) ≤ val (y.step (a - r)) + dist x y ^ 2 / r ^ 2 := by
  have h := (le_div_iff₀' (by positivity)).2 (convex_measure_le_lem_842 x y a hr)
  have := convex_measure_le_lem_2072 (inf_le_right : x.step a ⊓ y.step (a - r) ≤ _)
  unfold rel at h
  linarith

private theorem convex_measure_eventually_of_tendsto_lem_2 {α X : Type*} [PseudoMetricSpace X] {l : Filter α}
    {x : α → X} {x₀ : X} (hx : Tendsto x l (𝓝 x₀)) (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, dist (x n) x₀ ^ 2 / r ^ 2 < ε :=
  (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _).eventually_lt_const (by simpa)

theorem convex_measure_le_of_tendsto_lem_20 {L' : Type*} [CoreArithmeticExtendNs4 L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → FilteredRingGrading L}
    {y : α → FilteredRingGrading L'} {x₀ : FilteredRingGrading L} {y₀ : FilteredRingGrading L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) ≤ val ((y n).step a)) (a : ℝ) :
    val (x₀.step a) ≤ val (y₀.step a) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨b, hb, hbv⟩ := convex_measure_exists_lem_518 y₀ a (ε := ε / 3) (by positivity)
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨n, hn1, hn2⟩ := ((convex_measure_eventually_of_tendsto_lem_2 hx r (ε := ε / 3) (by positivity)).and
    (convex_measure_eventually_of_tendsto_lem_2 hy r (ε := ε / 3) (by positivity))).exists
  have e1 := convex_measure_le_lem_3110 x₀ (x n) a hr
  rw [dist_comm] at e1
  linarith [h n (a - r), convex_measure_le_lem_3110 (y n) y₀ (a - r) hr]

private local instance h_step_hyp_26034 (x : FilteredRingGrading L) : IsFiniteMeasure (complex_analytic_eq_lem_698 x x) :=
  (core_arithmetic_mem_lem_374 x x).choose_spec.1

private local instance h_step_hyp_32598 (x : FilteredRingGrading L) : IsFiniteMeasure x.schemes_curves_eq_lem_2 := by
  unfold schemes_curves_eq_lem_2
  infer_instance

private theorem convex_measure_eq_lem_5634 (x : FilteredRingGrading L) (a : ℝ) : x.schemes_curves_eq_lem_2.real (Set.Ici a) = val (x.step a) := by
  have h1 : (complex_analytic_eq_lem_698 x x).real (Set.Ici a ×ˢ Set.Ici a) = val (x.step a ⊓ x.step a) :=
    (core_arithmetic_mem_lem_374 x x).choose_spec.2 a a
  rw [schemes_curves_eq_lem_2, map_measureReal_apply measurable_fst measurableSet_Ici, ← Set.prod_univ,
    ← Set.Ici_union_Iio (a := a), Set.prod_union, measureReal_union
      (Set.disjoint_prod.2 (.inr (Set.Ici_disjoint_Iio le_rfl))) (measurableSet_Ici.prod
      measurableSet_Iio), h1, convex_measure_eq_lem_3104, rel, add_sub_cancel]

theorem convex_measure_eq_of_tendsto_lem_10 {L' : Type*} [CoreArithmeticExtendNs4 L'] {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → FilteredRingGrading L}
    {y : α → FilteredRingGrading L'} {x₀ : FilteredRingGrading L} {y₀ : FilteredRingGrading L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, val ((x n).step a) = val ((y n).step a)) : x₀.schemes_curves_eq_lem_2 = y₀.schemes_curves_eq_lem_2 := by
  refine Measure.ext_of_Ici _ _ fun a => ?_
  rw [← ofReal_measureReal, ← ofReal_measureReal, convex_measure_eq_lem_5634, convex_measure_eq_lem_5634,
    le_antisymm (convex_measure_le_of_tendsto_lem_20 hx hy (fun n b => (h n b).le) a)
      (convex_measure_le_of_tendsto_lem_20 hy hx (fun n b => (h n b).ge) a)]

theorem convex_measure_le_lem_3526 (t : ℝ≥0) {x y : FilteredRingGrading L} (h : x ≤ y) : t • x ≤ t • y := by
  intro a
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · simpa only [convex_measure_eq_lem_7182 ht] using h _

theorem convex_measure_ne_zero_lem_200 (A : ℝ≥0) {x y : FilteredRingGrading L} (h : x ≤ y) : x.convex_measure_le_lem_8 A ≤ y.convex_measure_le_lem_8 A := by
  intro a
  rw [convex_measure_le_lem_2954, convex_measure_le_lem_2954]
  split_ifs <;> simp [h a]

theorem convex_measure_eq_lem_1230 {t : ℝ≥0} (ht : t ≠ 0) (x : FilteredRingGrading L) (c : ℝ) :
    t • x.convex_measure_eq_lem_126 c = (t • x).convex_measure_eq_lem_126 (t * c) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  simp [convex_measure_eq_lem_7182 ht, sub_div, ht]

private theorem abs_le_lem_1206 (x : FilteredRingGrading L) (c d : ℝ) :
    dist (x.convex_measure_eq_lem_126 c) (x.convex_measure_eq_lem_126 d) ≤ |c - d| * √(mass_2 L) := by
  apply convex_measure_le_lem_1622 (abs_nonneg _) <;> intro a <;> simp only [convex_measure_eq_zero_lem_412] <;>
    exact x.anti (by linarith [le_abs_self (c - d), neg_abs_le (c - d)])

theorem tendsto_eq_lem_450 {α : Type*} {l : Filter α} {x : α → FilteredRingGrading L} {c : α → ℝ} {x₀ : FilteredRingGrading L}
    {c₀ : ℝ}
    (hx : Tendsto x l (𝓝 x₀)) (hc : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => (x n).convex_measure_eq_lem_126 (c n)) l (𝓝 (x₀.convex_measure_eq_lem_126 c₀)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (x₀.convex_measure_eq_lem_126 (c n)) _).trans
    (add_le_add (convex_measure_eq_lem_4590 (x n) x₀ (c n)).le (abs_le_lem_1206 x₀ (c n) c₀))) ?_
  simpa [Real.dist_eq] using hx.add ((tendsto_iff_dist_tendsto_zero.1 hc).mul_const (√(mass_2 L)))

end FilteredRingGrading
end PlacedTensorLiouville
