module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

private theorem integral_eq_of_integrable_lem_8 {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_eq_lem_304 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem tendsto_exists_of_abs_lem_2 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, sum_ne_zero_of_abs_lem⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (sum_ne_zero_of_abs_lem q)
  have h₂ := abs_le.1 (sum_ne_zero_of_abs_lem N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem sum_eq_lem_1996 (x y : J → M.F) : dist (convexMeasureDef_684 x) (convexMeasureDef_684 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, sum_eq_lem_264, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem convex_measure_eq_lem_958 (S : J → M.Sub Unit) : FilteredRingGrading.propIndicator (sum_eq_of_has_deriv_lem S) = convexMeasureDef_684 fun j => FilteredRingGrading.propIndicator (S j) := by
  ext1
  funext a
  change _ = sum_eq_of_has_deriv_lem fun j => (FilteredRingGrading.propIndicator (S j)).step a
  simp only [FilteredRingGrading.convex_measure_le_lem_1502]
  split_ifs
  exacts [convex_measure_eq_lem_6178.symm, rfl, matrix_linear_eq_lem_10586.symm]
end

theorem convex_measure_eq_lem_6914 (z : M.F) (q : ℕ) (a : ℝ) : (convexMeasureDef_428 z q).step a = sum_eq_of_has_deriv_lem fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem sqrt_eq_lem_28 (z z' : M.F) (q : ℕ) : dist (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, convexMeasureDef_428, convexMeasureDef_428, sum_eq_lem_1996]
  simp [FilteredRingGrading.convex_measure_eq_lem_4590]

theorem convex_measure_prop_lem_190 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) : z.ConvexMeasureNs78 R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixMatrixDef_154 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q))

def integrableMatrixMatrixDef (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.matrixDef_556 g q fun i => z.step (a - i)

theorem integrable_eq_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.integrableMatrixMatrixDef g q z a - 𝔟.integrableMatrixMatrixDef g q z' a := by
  have := (FilteredRingGrading.integrable_le_lem_4 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) (convexMeasureDef_428 z q)).sub
    (FilteredRingGrading.integrable_le_lem_4 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) (convexMeasureDef_428 z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem integral_eq_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrixMatrixDef_154 g z q - 𝔟.matrixMatrixDef_154 g z' q = ∫ a, (𝔟.integrableMatrixMatrixDef g q z a - 𝔟.integrableMatrixMatrixDef g q z' a) := by
  rw [matrixMatrixDef_154, matrixMatrixDef_154, sub_sub_sub_cancel_right, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 z' q), FilteredRingGrading.integral_le_lem_134,
    FilteredRingGrading.integral_le_lem_134, ← integral_sub (FilteredRingGrading.integrable_le_lem_4 _ _) (FilteredRingGrading.integrable_le_lem_4 _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem matrix_integral_eq_zero_lem (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrixMatrixDef_154 g 0 q = 0 := sub_self _

theorem integral_eq_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrixMatrixDef_154 g z q = ∫ a, (𝔟.integrableMatrixMatrixDef g q z a - 𝔟.integrableMatrixMatrixDef g q 0 a) := by
  rw [← integral_eq_of_matrix_lem_2, matrix_integral_eq_zero_lem, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem convex_measure_eq_lem_6370 {z : M.F} {R : ℝ} (hz : z.ConvexMeasureNs78 R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.integrableMatrixMatrixDef g (q + n) z a = 𝔟.integrableMatrixMatrixDef g q z a + n * 𝔟.artinGaloisDef_56 :=
  𝔟.convex_measure_eq_of_det_lem_8 hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem convex_measure_eq_lem_4728 {z : M.F} {R : ℝ} (hz : z.ConvexMeasureNs78 R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.integrableMatrixMatrixDef g (q + 1) z a = 𝔟.integrableMatrixMatrixDef g q z (a - 1) := by
  rw [integrableMatrixMatrixDef, 𝔟.convex_measure_eq_of_det_lem_12 hg (hz.high _ (by simpa using h)), integrableMatrixMatrixDef]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem convex_measure_lt_lem_88 {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.integrableMatrixMatrixDef g (2 * R) 0 a = R * 𝔟.artinGaloisDef_56 := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact FilteredRingGrading.convex_measure_le_lem_886 (by linarith [h.1])
  have top := 𝔟.convex_measure_eq_of_det_lem_8 hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => FilteredRingGrading.convex_measure_lt_lem_302 (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [det_ne_zero_lem_138, zero_add, zero_add] at top
  rw [two_mul, integrableMatrixMatrixDef, 𝔟.convex_measure_eq_of_det_lem_6 hg R bot, top]

theorem integral_eq_lem_268 {z : M.F} {R : ℕ} (hz : z.ConvexMeasureNs78 R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixMatrixDef_154 g z (q + 1) =
    𝔟.matrixMatrixDef_154 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.integrableMatrixMatrixDef g (2 * R) z a - R * 𝔟.artinGaloisDef_56) := by
  have h0 : (0 : M.F).ConvexMeasureNs78 R := FilteredRingGrading.integral_eq_zero_lem_2.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [integral_eq_of_matrix_lem, integral_eq_of_matrix_lem, integral_eq_of_integrable_lem_8 (𝔟.integrable_eq_of_matrix_lem g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.convex_measure_eq_lem_6370 hg hz le, 𝔟.convex_measure_eq_lem_6370 hg h0 le, 𝔟.convex_measure_lt_lem_88 hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.convex_measure_eq_lem_6370 hg hz le, 𝔟.convex_measure_eq_lem_6370 hg h0 le]
    ring
  · intro a ha
    rw [𝔟.convex_measure_eq_lem_4728 hg hz _ ha, 𝔟.convex_measure_eq_lem_4728 hg h0 _ ha]

theorem abs_le_lem_748 (z z' : M.F) (q : ℕ) :
    |𝔟.matrixMatrixDef_154 g z q / q - 𝔟.matrixMatrixDef_154 g z' q / q| ≤ √𝔟.artinGaloisDef_56 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := abs_le_lem_896 (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q)
  rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), FilteredRingGrading.integral_eq_lem_300, ConvexMeasureNs826.convex_measure_eq_lem_1920, 𝔟.convex_measure_eq_lem_3672 hg, sqrt_eq_lem_28,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', matrixMatrixDef_154, matrixMatrixDef_154, sub_sub_sub_cancel_right, convex_measure_eq_lem_500,
    convex_measure_eq_lem_500 (convexMeasureDef_428 z' q)]
  exact h

theorem tendsto_integral_eq_lem_4 {z : M.F} {R : ℕ} (hz : z.ConvexMeasureNs78 R) : Tendsto (fun q : ℕ => 𝔟.matrixMatrixDef_154 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.integrableMatrixMatrixDef g (2 * R) z a - R * 𝔟.artinGaloisDef_56))) :=
  tendsto_eq_lem_304 fun _ hq => 𝔟.integral_eq_lem_268 hg hz hq

theorem tendsto_eq_lem_204 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrixMatrixDef_154 g z q / q) atTop (𝓝 (𝔟.convex_measure_le_lem_46 g z)) := by
  refine tendsto_nhds_limUnder (tendsto_exists_of_abs_lem_2 fun ε hε => ?_)
  have lim := (FilteredRingGrading.tendsto_abs_integral_eq_lem_2 z).const_mul √𝔟.artinGaloisDef_56
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.tendsto_integral_eq_lem_4 hg (R := n) (FilteredRingGrading.convex_measure_prop_lem_1338 z n),
    fun q => (𝔟.abs_le_lem_748 hg _ _ q).trans hn.le⟩

theorem integral_eq_lem_328 {z : M.F} {R : ℕ} (hz : z.ConvexMeasureNs78 R) :
    𝔟.convex_measure_le_lem_46 g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.integrableMatrixMatrixDef g (2 * R) z a - R * 𝔟.artinGaloisDef_56) :=
  tendsto_nhds_unique (𝔟.tendsto_eq_lem_204 hg z) (𝔟.tendsto_integral_eq_lem_4 hg hz)

theorem abs_le_lem_264 (z z' : M.F) : |𝔟.convex_measure_le_lem_46 g z - 𝔟.convex_measure_le_lem_46 g z'| ≤ √𝔟.artinGaloisDef_56 * dist z z' :=
  le_of_tendsto' ((𝔟.tendsto_eq_lem_204 hg z).sub (𝔟.tendsto_eq_lem_204 hg z')).abs (𝔟.abs_le_lem_748 hg z z')

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
