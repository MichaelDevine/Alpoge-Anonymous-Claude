module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart52
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralEqIntegrablePart2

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
  obtain ⟨b, hb, hba⟩ := FilteredRingGrading.convex_measure_exists_lem_12 hx a
  refine ⟨a - b, sub_pos.2 hb, fun s hs => le_antisymm ?_ (x.anti hs.2)⟩
  rw [← hba]
  exact x.anti (by linarith [hs.1])

private theorem tendsto_le_lem_52 {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (|C| + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

omit [Field K] in
private theorem convex_measure_eq_lem_3652 [Infinite K] : (cofinite : Filter (OnePoint K)).NeBot := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ (OnePoint.coe_injective (X := K))
  infer_instance

namespace CoreArithmeticNs2430

def convexMeasureDef_50 (y : M.F) (hy : (Set.range y.step).Finite) : CoreArithmeticNs2430 M where
  step a := MatrixLinearNs1896.const (y.step a)
  fin := (hy.image MatrixLinearNs1896.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (MatrixLinearNs1896.convex_measure_eq_zero_lem_112 _).1
  anti _ _ h _ := convex_measure_le_lem_480 fun _ => y.anti h
  left a := (ConvexMeasureNs1432.convex_measure_exists_lem_470 hy a).imp fun _ h => h.imp_right fun h s hs => by rw [h s hs]
  low := (FilteredRingGrading.convex_measure_eq_lem_3892 hy).elim fun R hR => ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (FilteredRingGrading.convex_measure_eq_lem_3892 hy).elim fun R hR => ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem matrix_det_ne_zero_lem_34 (y : M.F) (hy) (p : K × K) : (convexMeasureDef_50 y hy).convex_measure_eq_lem_120 p = y :=
  FilteredRingGrading.ext <| funext fun a => (ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a).trans (MatrixLinearNs1896.convex_measure_eq_lem_1444 _ _)

theorem convex_measure_eq_of_matrix_det_lem_12 (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (convexMeasureDef_50 y hy).mvpoly_poly_ideal_eq_zero_lem_10 g hg q = convexMeasureDef_684 fun _ => y :=
  FilteredRingGrading.ext <| funext fun a =>
    (ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ a).trans ((MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ hg q).trans (ConvexMeasureRingNs.convex_measure_eq_lem_1106 (convex_measure_eq_lem_2670 _) a).symm)

variable (c : CoreArithmeticNs2430 M)

theorem convex_measure_eq_lem_5304 {p : K × K} (hp : p ≠ 0) : norm_integral_eq_of_measurable_lem (c.convex_measure_eq_lem_120 p) = √(c.convexMeasureDef_688 c) := by
  have h := (matrix_det_ne_zero_lem_90 (M := M) hp).tendsto_abs_eq_lem_6 (c := c) (x := c.convex_measure_eq_lem_120 p) fun a => by
    rw [CoreArithmeticNs2430.convex_measure_eq_lem_120, ConvexMeasureRingNs.convex_measure_eq_lem_1106]
  rw [← one_mul (c.convexMeasureDef_688 c), h, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]

theorem convex_measure_le_lem_2498 (z z' : M.F) (s : OnePoint K) :
    tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - tensorLiouvilleDef_126 z' (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) ≤ √(c.convexMeasureDef_688 c) * dist z z' := by
  rw [convex_measure_eq_lem_500 z, convex_measure_eq_lem_500 z', ← c.convex_measure_eq_lem_5304 (convex_measure_ne_zero_lem_80 s)]
  exact convex_measure_le_lem_66 _ _ _

variable [Infinite K]

theorem tendsto_eq_lem_254 (y : M.F) (hy) : Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 y (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite
    (𝓝 ((convexMeasureDef_50 y hy).convexMeasureDef_688 c)) :=
  (CoreArithmeticNs2430.tendsto_eq_lem_230 (convexMeasureDef_50 y hy) c).congr fun s => by rw [matrix_det_ne_zero_lem_34]

theorem tendsto_exists_lem_38 (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r) := by
  have := convex_measure_eq_lem_3652 (K := K)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  have hC : 0 < √(c.convexMeasureDef_688 c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := FilteredRingGrading.convex_measure_exists_lem_16 z (div_pos (div_pos hε four_pos) hC)
  rw [lt_div_iff₀ hC] at d
  have close : ∀ s, |tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - tensorLiouvilleDef_126 y (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))| < ε / 4 := fun s =>
    (abs_sub_le_iff.2 ⟨c.convex_measure_le_lem_2498 z y s, dist_comm z y ▸ c.convex_measure_le_lem_2498 y z s⟩).trans_lt
      (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.convexMeasureDef_688 c)])
  refine ⟨_, image_mem_map ((c.tendsto_eq_lem_254 y hy).eventually
    (Metric.ball_mem_nhds _ (div_pos hε four_pos))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs'
  have h₁ := close s
  have h₂ := close s'
  show |tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s)) - tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s'))| < ε
  rw [abs_lt] at h₁ h₂ hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

theorem convex_measure_le_of_matrix_det_lem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => tensorLiouvilleDef_126 z (c.convex_measure_eq_lem_120 (IsConvexMeasureExistsPred2 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ tensorLiouvilleDef_126 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_684 fun _ => z) := by
  have := convex_measure_eq_lem_3652 (K := K)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 ≤ (q : ℝ) * √(c.convexMeasureDef_688 c) + norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) * √q :=
    add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (convex_measure_eq_zero_lem_728 _) (Real.sqrt_nonneg _))
  refine tendsto_le_lem_52 (C := (q : ℝ) * √(c.convexMeasureDef_688 c) + norm_integral_eq_of_measurable_lem (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, -, hy, -, d⟩ := FilteredRingGrading.convex_measure_exists_lem_16 z hδ
  have e₀ := (convex_measure_eq_of_matrix_det_lem_10 hg q).convex_measure_le_lem_3224 (c := convexMeasureDef_50 y hy) (c' := c)
    (x := convexMeasureDef_684 fun _ : Fin q => y) (y := c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (fun a => by rw [← convex_measure_eq_of_matrix_det_lem_12 y hy hg q, CoreArithmeticNs2430.mvpoly_poly_ideal_eq_zero_lem_10, ConvexMeasureRingNs.convex_measure_eq_lem_1106])
    (fun a => by rw [CoreArithmeticNs2430.mvpoly_poly_ideal_eq_zero_lem_10, ConvexMeasureRingNs.convex_measure_eq_lem_1106])
  rw [convex_measure_eq_lem_500] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.tendsto_eq_lem_254 y hy)) fun s => c.convex_measure_le_lem_2498 z y s) hq
  have mvpoly_poly_det_exists_lem_2 : dist (convexMeasureDef_684 fun _ : Fin q => y) (convexMeasureDef_684 fun _ => z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, sum_eq_lem_1996, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := convex_measure_le_lem_66 (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) (convexMeasureDef_684 fun _ : Fin q => y) (convexMeasureDef_684 fun _ => z)
  rw [mvpoly_poly_det_exists_lem_2] at e₂
  have e₃ := mul_le_mul_of_nonneg_left d.le hC
  nlinarith

end CoreArithmeticNs2430
end ConvexMeasureNs2026
end PlacedTensorLiouville
