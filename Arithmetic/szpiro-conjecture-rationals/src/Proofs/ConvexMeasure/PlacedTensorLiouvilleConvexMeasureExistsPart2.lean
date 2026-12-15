module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart21
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrable

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureNs1432.convex_measure_exists_lem_470 {L : Type*} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, sum_ne_zero_of_abs_lem⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendsto_lt_lem_12 a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact sum_ne_zero_of_abs_lem ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (ConvexMeasureNs2062.convex_measure_le_lem_460 (x.anti lt.le) e.le).symm

private theorem tendsto_le_lem_52 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace CoreArithmeticNs2430

def convexMeasureDef_50 (y : M.F) (hy : (Set.range y.step).Finite) : CoreArithmeticNs2430 M where
  step a := MatrixLinearNs1896.const (y.step a)
  fin := (hy.image MatrixLinearNs1896.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1
  anti _ _ h _ := convex_measure_le_lem_480 fun _ => y.anti h
  left a := (ConvexMeasureNs1432.convex_measure_exists_lem_470 hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (FilteredRingGrading.convex_measure_eq_lem_3180 hy).low.imp fun _ => congrArg _
  high := (FilteredRingGrading.convex_measure_eq_lem_3180 hy).high.imp fun _ => congrArg _

theorem matrix_det_ne_zero_lem_34 (y : M.F) (hy) (p : K × K) : (convexMeasureDef_50 y hy).convex_measure_eq_lem_120 p = y :=
  FilteredRingGrading.ext (funext fun _ => MatrixLinearNs1896.convex_measure_eq_lem_1444 _ p)

theorem convex_measure_eq_of_matrix_det_lem_12 (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (convexMeasureDef_50 y hy).mvpoly_poly_ideal_eq_zero_lem_10 g hg q = convexMeasureDef_684 fun _ => y :=
  FilteredRingGrading.ext (funext fun _ => MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ hg q)

variable (c : CoreArithmeticNs2430 M)

theorem convex_measure_eq_lem_5304 {p : K × K} (hp : p ≠ 0) : norm_integral_eq_of_measurable_lem (c.convex_measure_eq_lem_120 p) = √(c.convexMeasureDef_688 c) := by
  rw [← one_mul (c.convexMeasureDef_688 c), (matrix_det_ne_zero_lem_90 hp).tendsto_abs_eq_lem_6 (x := c.convex_measure_eq_lem_120 p) fun _ => rfl, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]

theorem convex_measure_le_lem_2498 (z z' : M.F) (s : OnePoint K) :
    tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - tensorLiouvilleDef_126 z' (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) ≤ √(c.convexMeasureDef_688 c) * dist z z' := by
  rw [convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z', ← c.convex_measure_eq_lem_5304 (convex_measure_ne_zero_lem_80 s)]
  exact convex_measure_le_lem_66 _ z z'

variable [Infinite K]

theorem tendsto_eq_lem_254 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 y (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite
    (𝓝 ((convexMeasureDef_50 y hy).convexMeasureDef_688 c)) := by
  simpa only [matrix_det_ne_zero_lem_34] using (convexMeasureDef_50 y hy).tendsto_eq_lem_230 c

theorem tendsto_exists_lem_38 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, sum_ne_zero_of_abs_lem⟩ := z.convex_measure_exists_lem_60 (ε := ε / 4 / (√(c.convexMeasureDef_688 c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at sum_ne_zero_of_abs_lem
  refine ⟨Metric.ball ((convexMeasureDef_50 y hy).convexMeasureDef_688 c) (ε / 2), ?_, fun u hu v core_arithmetic_eq_lem_15176 =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu core_arithmetic_eq_lem_15176).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto_eq_lem_254 y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.convex_measure_le_lem_2498 z y s
  have h₂ := c.convex_measure_le_lem_2498 y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem convex_measure_le_of_matrix_det_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ tensorLiouvilleDef_126 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_684 fun _ => z) := by
  refine tendsto_le_lem_52 (C := q * √(c.convexMeasureDef_688 c) + norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, sum_ne_zero_of_abs_lem⟩ := z.convex_measure_exists_lem_60 hδ
  have h₁ : r - (convexMeasureDef_50 y hy).convexMeasureDef_688 c ≤ √(c.convexMeasureDef_688 c) * δ :=
    le_of_tendsto' (hr.sub (c.tendsto_eq_lem_254 y hy)) fun s =>
      (c.convex_measure_le_lem_2498 z y s).trans (mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem.le (Real.sqrt_nonneg _))
  have h₂ := (convex_measure_eq_of_matrix_det_lem_10 hg q).convex_measure_le_lem_3224 (c := convexMeasureDef_50 y hy) (c' := c) (x := (convexMeasureDef_50 y hy).mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
    (y := c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (fun _ => rfl) fun _ => rfl
  rw [convex_measure_eq_of_matrix_det_lem_12, convex_measure_eq_lem_500] at h₂
  have sum : dist (convexMeasureDef_684 fun _ : Fin q => y) (convexMeasureDef_684 fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, sum_eq_lem_1996, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem.le (Real.sqrt_nonneg _)
  have h₃ := (convex_measure_le_lem_66 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (convex_measure_eq_zero_lem_728 _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end CoreArithmeticNs2430
end ConvexMeasureNs2026
end PlacedTensorLiouville
