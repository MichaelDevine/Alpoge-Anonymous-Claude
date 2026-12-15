module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816
import Proofs.MatrixLinear.PlacedTensorLiouvilleNormalMatrixLinearEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart23
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666
namespace ConvexMeasureNs2026
namespace CoreArithmeticNs112
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {k : ℕ}

theorem sum_eq_lem_1554 {J : Type} [Fintype J] (x : J → M.F) : (convexMeasureDef_684 x).integrable_integral_eq_of_tendsto_lem = ∑ j, (x j).integrable_integral_eq_of_tendsto_lem := by
  have one : convexMeasureDef_684 (fun _ : J => (FilteredRingGrading.const 1 : M.F)) = FilteredRingGrading.const 1 := FilteredRingGrading.ext (funext fun a => by
    change sum_eq_of_has_deriv_lem (fun _ => (FilteredRingGrading.const 1 : M.F).step a) = _
    simp only [FilteredRingGrading.convex_measure_le_lem_3048]
    split_ifs
    exacts [convex_measure_eq_lem_6178, matrix_linear_eq_lem_10586])
  simpa only [one, FilteredRingGrading.convex_measure_eq_lem_1096, one_mul] using sum_eq_lem_264 (fun _ => FilteredRingGrading.const 1) x

theorem convex_measure_eq_lem_4768 (q : ℕ) : mass_2 (M.Sub (Fin q)) = q * M.mass_2 :=
  (ConvexMeasureNs826.card_eq_lem_38 (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem card_eq_lem_162 (z : M.F) (q : ℕ) : (convexMeasureDef_428 z q).integrable_integral_eq_of_tendsto_lem = (convexMeasureDef_428 (0 : M.F) q).integrable_integral_eq_of_tendsto_lem + q * z.integrable_integral_eq_of_tendsto_lem := by
  simp only [convexMeasureDef_428, sum_eq_lem_1554, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.convex_measure_eq_zero_lem_854, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem convex_measure_eq_lem_6914 (z : M.F) (q : ℕ) (a : ℝ) : (convexMeasureDef_428 z q).step a = sum_eq_of_has_deriv_lem fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem convex_measure_ne_zero_lem_158 (z : M.F) (c : ℝ) (q : ℕ) : convexMeasureDef_428 (z.convex_measure_eq_lem_126 c) q = (convexMeasureDef_428 z q).convex_measure_eq_lem_126 c :=
  FilteredRingGrading.ext (funext fun a => by simp only [convex_measure_eq_lem_6914, FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_right_comm])

theorem convex_measure_eq_lem_212 {L : Type*} [CoreArithmeticExtendNs4 L] {t : ℝ≥0} (ht : t ≠ 0) (x : FilteredRingGrading L) (c : ℝ) :
    t • x.convex_measure_eq_lem_126 c = (t • x).convex_measure_eq_lem_126 (t * c) := FilteredRingGrading.ext (funext fun a => by
  rw [FilteredRingGrading.convex_measure_eq_zero_lem_412, FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_lem_7182 ht, FilteredRingGrading.convex_measure_eq_zero_lem_412, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem convex_measure_eq_lem_2774 (c : CoreArithmeticNs2430 M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).integrable_integral_eq_of_tendsto_lem = q * (c.convex_measure_eq_lem_120 p).integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.abs_integral_le_lem, FilteredRingGrading.abs_integral_le_lem, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).step a) = q * (c.step a).artinGaloisDef_56 := (c.step a).convex_measure_eq_lem_3672 hg q
  have h₂ : val ((c.convex_measure_eq_lem_120 p).step a) = (c.step a).artinGaloisDef_56 := (c.step a).convex_measure_ne_zero_lem_90 hp
  simp only [h₁, h₂, convex_measure_eq_lem_4768, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem convex_measure_mem_lem_448 (𝔟 : MatrixLinearNs1896 M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 g m).1 := by
  rw [← 𝔟.convex_measure_le_lem_2844 hg m n, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
  convert hy using 1
  funext r
  simp only [matrix_sum_iff_lem_12, matrixCoeffDef_6, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : Data2 M k) (hk : 2 ≤ k) (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem convex_measure_eq_lem_1692 (q : ℕ) : convexMeasureDef_428 (0 : M.F) q ⊞₂ ξ⁻¹ • D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q = convexMeasureDef_428 (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) q := by
  refine FilteredRingGrading.convex_measure_eq_lem_494 (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (matrix_linear_iff_lem_502 (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [FilteredRingGrading.convex_measure_ne_zero_lem_168, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (matrix_linear_iff_lem_502 (fun i : Fin q => (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := matrix_linear_eq_of_matrix_det_lem_156 D hk hg hoff _ m (convex_measure_mem_lem_448 hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (matrix_linear_iff_lem_502 _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 (inv_ne_zero h0)]
    refine (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [card_eq_lem_162, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12, convex_measure_eq_lem_2774 hg _ hoff.1, mul_left_comm]

theorem convex_measure_le_lem_4156 (q : ℕ) (y : FilteredRingGrading (M.Sub (Fin q))) : tensorLiouvilleDef_126 (D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q) y / ξ ≤
    tensorLiouvilleDef_126 (convexMeasureDef_428 (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) q) y - tensorLiouvilleDef_126 (convexMeasureDef_428 (0 : M.F) q) y := by
  have := convex_measure_le_lem_3684 y (convexMeasureDef_428 (0 : M.F) q) (ξ⁻¹ • D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q)
  rw [convex_measure_eq_lem_1692 hg D hk hoff hξ h0, convex_measure_eq_lem_5064, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [convex_measure_eq_lem_500 _ y]
  linarith

include hg in
theorem convex_measure_le_lem_840 (c : CoreArithmeticNs2430 M) : D.matrixLinearDef_38.convexMeasureDef_492 c / ξ ≤ c.convex_measure_le_lem_46 g (ξ⁻¹ • D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)) := by
  refine ge_of_tendsto (c.tendsto_eq_lem_384 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.matrixLinearDef_38.matrix_linear_le_lem_578 hg c q) ξ.coe_nonneg).trans (convex_measure_le_lem_4156 hg D hk hoff hξ h0 q _)

include hg in
theorem convex_measure_le_lem_3520 (hM : M.mass_2 = 1) (z : M.F) :
    norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).matrix_linear_eq_lem_3254 ^ 2 / ξ - dist z.matrix_linear_eq_lem_3254 (ξ⁻¹ • (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).matrix_linear_eq_lem_3254) * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).matrix_linear_eq_lem_3254
      + z.integrable_integral_eq_of_tendsto_lem * (D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).integrable_integral_eq_of_tendsto_lem ≤ D.matrixLinearDef_38.convex_measure_le_lem_46 g z := by
  refine ge_of_tendsto (D.matrixLinearDef_38.tendsto_eq_lem_384 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := convex_measure_le_lem_4156 hg D hk hoff hξ h0 q ((D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q).convex_measure_eq_lem_126 (-(D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)).integrable_integral_eq_of_tendsto_lem))
  have coreArithmeticDef_2596 := convex_measure_eq_lem_2774 hg D.matrixLinearDef_38 hoff.1 q
  have coreArithmeticDef_438 := D.matrixLinearDef_38.convex_measure_le_lem_1336 hg q
  rw [D.matrixLinearDef_38.matrix_linear_le_lem_1108 hoff.1] at coreArithmeticDef_438
  set h := D.matrixLinearDef_38.convex_measure_eq_lem_120 (matrixMatrixDef_62 g)
  set H := D.matrixLinearDef_38.mvpoly_poly_ideal_eq_zero_lem_10 g hg q
  have m0 : (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_zero_lem_802, coreArithmeticDef_2596, convex_measure_eq_lem_4768, hM]; ring
  have h_step_hyp_45696 : tensorLiouvilleDef_126 H (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)) = q * norm_integral_eq_of_measurable_lem h.matrix_linear_eq_lem_3254 ^ 2 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_5708, convex_measure_eq_zero_lem_266, coreArithmeticDef_438, coreArithmeticDef_2596, FilteredRingGrading.convex_measure_eq_lem_4926 (L := M.Sub Unit) hM]; ring
  have n0 : norm_integral_eq_of_measurable_lem (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)) ^ 2 = q * norm_integral_eq_of_measurable_lem h.matrix_linear_eq_lem_3254 ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266, FilteredRingGrading.convex_measure_eq_lem_1172, m0, h_step_hyp_45696, mul_zero, add_zero]
  have IsSumZmodLePred8 := convex_measure_le_lem_66 (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)) (convexMeasureDef_428 (ξ⁻¹ • h.matrix_linear_eq_lem_3254) q) (convexMeasureDef_428 z.matrix_linear_eq_lem_3254 q)
  have bound : norm_integral_eq_of_measurable_lem (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)) * dist (convexMeasureDef_428 (ξ⁻¹ • h.matrix_linear_eq_lem_3254) q) (convexMeasureDef_428 z.matrix_linear_eq_lem_3254 q) =
      q * (dist z.matrix_linear_eq_lem_3254 (ξ⁻¹ • h.matrix_linear_eq_lem_3254) * norm_integral_eq_of_measurable_lem h.matrix_linear_eq_lem_3254) := by
    refine (sq_eq_sq₀ (mul_nonneg (convex_measure_eq_zero_lem_728 _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (convex_measure_eq_zero_lem_728 _)))).1 ?_
    rw [mul_pow, n0, matrix_linear_mem_lem_226, dist_comm]; ring
  have e₁ : tensorLiouvilleDef_126 (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)) (convexMeasureDef_428 (ξ⁻¹ • h.matrix_linear_eq_lem_3254) q) = tensorLiouvilleDef_126 (convexMeasureDef_428 (ξ⁻¹ • h) q) (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)) := by
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_eq_lem_212 (inv_ne_zero h0), convex_measure_ne_zero_lem_158, FilteredRingGrading.convex_measure_eq_lem_5708, m0, mul_zero, add_zero,
      convex_measure_eq_lem_500]
  have e₂ : tensorLiouvilleDef_126 (H.convex_measure_eq_lem_126 (-h.integrable_integral_eq_of_tendsto_lem)) (convexMeasureDef_428 z.matrix_linear_eq_lem_3254 q) = tensorLiouvilleDef_126 (convexMeasureDef_428 z q) H - h.integrable_integral_eq_of_tendsto_lem * (convexMeasureDef_428 z q).integrable_integral_eq_of_tendsto_lem := by
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, convex_measure_ne_zero_lem_158, FilteredRingGrading.convex_measure_eq_lem_5708, m0, mul_zero, add_zero, FilteredRingGrading.convex_measure_eq_lem_1172, convex_measure_eq_lem_500]; ring
  rw [bound, e₁, e₂, card_eq_lem_162] at IsSumZmodLePred8
  rw [h_step_hyp_45696, FilteredRingGrading.convex_measure_eq_lem_5708 (convexMeasureDef_428 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end CoreArithmeticNs112
end ConvexMeasureNs2026
end PlacedTensorLiouville
