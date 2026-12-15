module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2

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
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a => (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_eq_lem_304 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq => ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

private theorem tendsto_exists_of_abs_lem_2 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hm.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hc n)
  have h2 := abs_le.1 (hc N)
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ hN n hn)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

section
variable {J : Type} [Fintype J]
theorem sum_eq_lem_1996 (x y : J → M.F) : dist (convexMeasureDef_684 x) (convexMeasureDef_684 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, sum_eq_lem_264]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem convex_measure_eq_lem_958 (S : J → M.Sub Unit) : FilteredRingGrading.propIndicator (sum_eq_of_has_deriv_lem S) = convexMeasureDef_684 fun j => FilteredRingGrading.propIndicator (S j) := by
  ext1; funext a
  show _ = sum_eq_of_has_deriv_lem fun j => (FilteredRingGrading.propIndicator (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [FilteredRingGrading.convex_measure_le_lem_1502, h0, h1, convex_measure_eq_lem_6178, matrix_linear_eq_lem_10586]
end

theorem convex_measure_eq_lem_6914 (z : M.F) (q : ℕ) (a : ℝ) : (convexMeasureDef_428 z q).step a = sum_eq_of_has_deriv_lem fun i : Fin q => z.step (a - (i : ℕ)) := by
  simp only [convexMeasureDef_428, ← FilteredRingGrading.convex_measure_eq_zero_lem_412]
  rfl

theorem sqrt_eq_lem_28 (z z' : M.F) (q : ℕ) : dist (convexMeasureDef_428 z q) (convexMeasureDef_428 z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, convexMeasureDef_428, convexMeasureDef_428, sum_eq_lem_1996]
  simp only [FilteredRingGrading.convex_measure_eq_lem_4590, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem convex_measure_prop_lem_190 {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) : z.ConvexMeasureNs78 R := by
  refine ⟨fun a ha => eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha => ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace MatrixLinearNs1896
variable (𝔟 : MatrixLinearNs1896 M) {g : Matrix (Fin 2) (Fin 2) K}

def matrixMatrixDef_154 (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  tensorLiouvilleDef_126 (convexMeasureDef_428 z q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q))

def integrableMatrixMatrixDef (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.matrixDef_556 g q fun i => z.step (a - i)

private theorem convex_measure_eq_lem_1004 (q : ℕ) (z : M.F) (a : ℝ) :
    ConvexMeasureNs2062.val (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q ⊓ (convexMeasureDef_428 z q).step a) = 𝔟.integrableMatrixMatrixDef g q z a := by
  rw [convex_measure_eq_lem_6914]
  rfl

theorem integrable_eq_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.integrableMatrixMatrixDef g q z a - 𝔟.integrableMatrixMatrixDef g q z' a := by
  refine ((FilteredRingGrading.integrable_le_lem_4 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) (convexMeasureDef_428 z q)).sub
    (FilteredRingGrading.integrable_le_lem_4 (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q) (convexMeasureDef_428 z' q))).congr (.of_forall fun a => ?_)
  simp only [Pi.sub_apply, convex_measure_eq_lem_1004, sub_sub_sub_cancel_right]

theorem integral_eq_of_matrix_lem_2 (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.matrixMatrixDef_154 g z q - 𝔟.matrixMatrixDef_154 g z' q = ∫ a, (𝔟.integrableMatrixMatrixDef g q z a - 𝔟.integrableMatrixMatrixDef g q z' a) := by
  rw [matrixMatrixDef_154, matrixMatrixDef_154, sub_sub_sub_cancel_right, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (convexMeasureDef_428 z' q), FilteredRingGrading.integral_le_lem_134,
    FilteredRingGrading.integral_le_lem_134, ← integral_sub (FilteredRingGrading.integrable_le_lem_4 _ _) (FilteredRingGrading.integrable_le_lem_4 _ _)]
  simp only [convex_measure_eq_lem_1004, sub_sub_sub_cancel_right]

theorem matrix_integral_eq_zero_lem (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.matrixMatrixDef_154 g 0 q = 0 := sub_self _

theorem integral_eq_of_matrix_lem (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.matrixMatrixDef_154 g z q = ∫ a, (𝔟.integrableMatrixMatrixDef g q z a - 𝔟.integrableMatrixMatrixDef g q 0 a) := by
  rw [← integral_eq_of_matrix_lem_2, matrix_integral_eq_zero_lem, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem convex_measure_eq_lem_6370 {z : M.F} {R : ℝ} (hz : z.ConvexMeasureNs78 R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.integrableMatrixMatrixDef g (q + n) z a = 𝔟.integrableMatrixMatrixDef g q z a + n * 𝔟.artinGaloisDef_56 :=
  𝔟.convex_measure_eq_of_det_lem_8 hg (fun i hi => hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem convex_measure_eq_lem_4728 {z : M.F} {R : ℝ} (hz : z.ConvexMeasureNs78 R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.integrableMatrixMatrixDef g (q + 1) z a = 𝔟.integrableMatrixMatrixDef g q z (a - 1) := by
  rw [integrableMatrixMatrixDef, 𝔟.convex_measure_eq_of_det_lem_12 hg (X := fun i : ℕ => z.step (a - i)) (by simpa using hz.high a h)]
  simp [integrableMatrixMatrixDef, sub_add_eq_sub_sub_swap]

theorem convex_measure_lt_lem_88 {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.integrableMatrixMatrixDef g (2 * R) 0 a = R * 𝔟.artinGaloisDef_56 := by
  have top : ∀ i ≥ R, (0 : M.F).step (a - i) = ⊤ := fun i hi => by
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_left (by linarith [h.2, show (R : ℝ) ≤ i by exact_mod_cast hi])]
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]
  rw [integrableMatrixMatrixDef, two_mul, 𝔟.convex_measure_eq_of_det_lem_6 hg R (X := fun i : ℕ => (0 : M.F).step (a - i)) bot]
  simpa [𝔟.det_ne_zero_lem_138] using 𝔟.convex_measure_eq_of_det_lem_8 hg (q := 0)
    (X := fun i : ℕ => (0 : M.F).step (a - ↑(i + R))) (fun i _ => top _ (by omega)) R

theorem integral_eq_lem_268 {z : M.F} {R : ℕ} (hz : z.ConvexMeasureNs78 R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.matrixMatrixDef_154 g z (q + 1) =
    𝔟.matrixMatrixDef_154 g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.integrableMatrixMatrixDef g (2 * R) z a - R * 𝔟.artinGaloisDef_56) := by
  have h0 : (0 : M.F).ConvexMeasureNs78 R := FilteredRingGrading.integral_eq_zero_lem_2.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [integral_eq_of_matrix_lem, integral_eq_of_matrix_lem]
  refine (integral_eq_of_integrable_lem_8 (𝔟.integrable_eq_of_matrix_lem g q z 0) R (fun a ha => ?_) (fun a ha => ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)))
  · rw [𝔟.convex_measure_eq_lem_6370 hg hz (ha.trans hq') 1, 𝔟.convex_measure_eq_lem_6370 hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.convex_measure_eq_lem_4728 hg hz q ha, 𝔟.convex_measure_eq_lem_4728 hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.convex_measure_eq_lem_6370 hg hz le, 𝔟.convex_measure_eq_lem_6370 hg h0 le, 𝔟.convex_measure_lt_lem_88 hg ha]
  ring

theorem abs_le_lem_748 (z z' : M.F) (q : ℕ) :
    |𝔟.matrixMatrixDef_154 g z q / q - 𝔟.matrixMatrixDef_154 g z' q / q| ≤ √𝔟.artinGaloisDef_56 * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : norm_integral_eq_of_measurable_lem (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q)) = √q * √𝔟.artinGaloisDef_56 := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.convex_measure_eq_lem_3672 (g := g) hg q, ← Real.sqrt_sq (convex_measure_eq_zero_lem_728 (FilteredRingGrading.propIndicator (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g q))),
      FilteredRingGrading.integral_eq_lem_300]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', matrixMatrixDef_154, matrixMatrixDef_154, sub_sub_sub_cancel_right,
    convex_measure_eq_lem_500 (convexMeasureDef_428 z q), convex_measure_eq_lem_500 (convexMeasureDef_428 z' q)]
  refine (abs_le_lem_896 _ _ _).trans (le_of_eq ?_)
  rw [hn, sqrt_eq_lem_28]
  linear_combination (√𝔟.artinGaloisDef_56 * dist z z') * Real.mul_self_sqrt hq'.le

theorem tendsto_integral_eq_lem_4 {z : M.F} {R : ℕ} (hz : z.ConvexMeasureNs78 R) : Tendsto (fun q : ℕ => 𝔟.matrixMatrixDef_154 g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.integrableMatrixMatrixDef g (2 * R) z a - R * 𝔟.artinGaloisDef_56))) :=
  tendsto_eq_lem_304 fun _ hq => 𝔟.integral_eq_lem_268 hg hz hq

theorem tendsto_eq_lem_204 (z : M.F) : Tendsto (fun q : ℕ => 𝔟.matrixMatrixDef_154 g z q / q) atTop (𝓝 (𝔟.convex_measure_le_lem_46 g z)) := by
  refine tendsto_nhds_limUnder (tendsto_exists_of_abs_lem_2 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((FilteredRingGrading.tendsto_abs_integral_eq_lem z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.artinGaloisDef_56 + 1)))).exists
  refine ⟨_, _, 𝔟.tendsto_integral_eq_lem_4 hg (R := n) (by simpa using FilteredRingGrading.convex_measure_prop_lem_1338 z n), fun q => ?_⟩
  refine (𝔟.abs_le_lem_748 hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem integral_eq_lem_328 {z : M.F} {R : ℕ} (hz : z.ConvexMeasureNs78 R) :
    𝔟.convex_measure_le_lem_46 g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.integrableMatrixMatrixDef g (2 * R) z a - R * 𝔟.artinGaloisDef_56) :=
  tendsto_nhds_unique (𝔟.tendsto_eq_lem_204 hg z) (𝔟.tendsto_integral_eq_lem_4 hg hz)

theorem abs_le_lem_264 (z z' : M.F) : |𝔟.convex_measure_le_lem_46 g z - 𝔟.convex_measure_le_lem_46 g z'| ≤ √𝔟.artinGaloisDef_56 * dist z z' :=
  le_of_tendsto ((𝔟.tendsto_eq_lem_204 hg z).sub (𝔟.tendsto_eq_lem_204 hg z')).abs
    (.of_forall fun q => 𝔟.abs_le_lem_748 hg z z' q)

end MatrixLinearNs1896
end ConvexMeasureNs2026
end PlacedTensorLiouville
