module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart2
public import Proofs.CoreArithmetic.PolynomialRingsNs34CoreArithmetic3260
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ConvexMeasure144
public import Proofs.ConvexMeasure.ConvexMeasureNs966IntegralLe154
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureExistsPart7
public import Proofs.ConvexMeasure.MatrixLinearNs370AbelianHeightsNs22Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart32
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMem1780Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966.ConvexMeasureNs1058

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem matrix_linear_eq_lem_2092 {A : MatrixLinearNs110} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : ConvexMeasureExactNs u (R / t)) : (t • u).convex_measure_le_lem_8 (R : ℝ≥0) = t • u := by
  have matrix_linear_exists_lem_1318 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply FilteredRingGrading.ext
  funext a
  rw [FilteredRingGrading.convex_measure_le_lem_2954, FilteredRingGrading.convex_measure_eq_lem_7182 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ matrix_linear_exists_lem_1318, neg_mul, div_mul_cancel₀ _ matrix_linear_exists_lem_1318.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) matrix_linear_exists_lem_1318

theorem core_arithmetic_le_lem_6688 {A : MatrixLinearNs110} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : ConvexMeasureExactNs u (R / t)) (hud : dist u x ≤ o) :
    dist (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass_2 (A.M.Sub Unit) = 1 := convex_measure_eq_lem_2252 A
  have coreArithmeticDef_1016 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (δ := 1) (θ := 0) one_pos ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (FilteredRingGrading.abs_integral_eq_lem_10 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [matrix_linear_eq_lem_2092 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
    have h3 := dist_triangle ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • u) (t • x)
    linarith [dist_comm (t • u) (t • x)]
  have h3 := dist_triangle (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (t • x)) ((t • x).convex_measure_le_lem_8 (R : ℝ≥0))]

theorem convex_measure_le_of_log_lem_10 {c : ℕ} (hc : 1 ≤ c) {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hR : ConvexMeasureNs326 c sc g) {Θ : ℝ}
    (h_mem_hyp_3552 : Real.log (g.β * sc.T) ≤ Θ) (h_le_hyp_15186 : sc.n * Real.log sc.Y ≤ Θ) : 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ := by
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 hc
    linarith
  have h_le_hyp_5008 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_le_lem_1052
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith

theorem abs_le_lem_384 (c : ℕ) (hc : 20 ≤ c) : 10 * c + 116 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [h]
    omega

theorem convex_measure_le_lem_3082 {c : ℕ} (hc : 20 ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    (10 * (c : ℝ) + 116) * Θ ≤ Θ ^ c := by
  have h1 : (10 * (c : ℝ) + 116) ≤ 2 ^ (c - 1) := by exact_mod_cast abs_le_lem_384 c hc
  have h2 : (2 : ℝ) ^ (c - 1) ≤ Θ ^ (c - 1) := pow_le_pow_left₀ (by norm_num) hΘ _
  have h3 : Θ ^ c = Θ ^ (c - 1) * Θ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)

theorem core_arithmetic_le_lem_2638 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_lem_202 {k σ s T sq dg P n hi M Θ matrixDef_284 L2 a : ℝ} (hk : 3 ≤ k) (hσ1 : 1 ≤ σ) (hs0 : 0 ≤ s)
    (h_step_hyp_36098 : s ≤ σ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M) (hP0 : 0 ≤ P) (hn : n ≤ Θ) (core_arithmetic_le_lem_1142 : 0 ≤ n)
    (hΘ : 2 ≤ Θ) (hcR : 0 ≤ matrixDef_284) (h_le_hyp_4022 : 0 ≤ L2) (val_fld_5668 : L2 ≤ 1) (hsq : sq ≤ M * n)
    (matrix_linear_eq_lem_5466 : -(M * n * hi) ≤ dg) (hhi : 0 ≤ hi) (h4 : 4 * hi ≤ k * σ) (ha : 0 ≤ a)
    (h_le_hyp_14488 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      matrixDef_284 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    a ≤ (matrixDef_284 + 5) * M * Θ := by
  have h_le_hyp_11494 : 0 ≤ σ := by linarith
  have hK0 : 0 < k * σ := mul_pos (by linarith) (by linarith)
  have hK2 : 0 ≤ (k * σ) ^ 2 := sq_nonneg _
  have prop_fld_1538 : 0 ≤ M := by linarith
  have h_le_hyp_8008 : M * n ≤ M * Θ := mul_le_mul_of_nonneg_left hn prop_fld_1538
  have h_le_hyp_7964 : 0 ≤ M * n := mul_nonneg prop_fld_1538 core_arithmetic_le_lem_1142
  have t1 : k ^ 2 * σ ^ 2 * sq ≤ (k * σ) ^ 2 * (M * Θ) := by
    have h := mul_le_mul_of_nonneg_left (hsq.trans h_le_hyp_8008) hK2
    calc k ^ 2 * σ ^ 2 * sq = (k * σ) ^ 2 * sq := by ring
      _ ≤ _ := h
  have t2 : -(2 * k * σ * dg) ≤ (k * σ) ^ 2 * (M * Θ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5466 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h2 : M * n * hi ≤ M * n * (k * σ / 4) := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_7964
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h5 := mul_le_mul_of_nonneg_left h_le_hyp_8008 hK2
    linarith
  have matrix_linear_le_lem_2088 : 2 * P * n * hi ^ 2 * L2 ≤ (k * σ) ^ 2 * (M * Θ) / 8 := by
    have h_step_hyp_26740 : hi ≤ k * σ / 4 := by linarith
    have hh : hi ^ 2 ≤ (k * σ) ^ 2 / 16 := by linarith [mul_le_mul h_step_hyp_26740 h_step_hyp_26740 hhi (by linarith)]
    have h_mem_hyp_3346 : P * n ≤ M * Θ := mul_le_mul hP hn core_arithmetic_le_lem_1142 (by linarith)
    have h_le_hyp_14714 : P * n * L2 ≤ M * Θ := by
      linarith [mul_le_of_le_one_right (mul_nonneg hP0 core_arithmetic_le_lem_1142) val_fld_5668]
    have h_ne_zero_hyp_1918 : 0 ≤ P * n * L2 := mul_nonneg (mul_nonneg hP0 core_arithmetic_le_lem_1142) h_le_hyp_4022
    have h := mul_le_mul (by linarith : 2 * (P * n * L2) ≤ 2 * (M * Θ)) hh (sq_nonneg hi) (by linarith [mul_nonneg prop_fld_1538 (by linarith : (0 : ℝ) ≤ Θ)])
    linarith
  have hX : k ^ 2 * σ * s ≤ (k * σ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h_step_hyp_36098 (mul_nonneg (sq_nonneg k) h_le_hyp_11494)]
  have h_step_hyp_40776 : 0 ≤ matrixDef_284 * (M ^ 2 * Θ + 1) := mul_nonneg hcR (by linarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ Θ)])
  have matrix_linear_lt_lem_352 := mul_le_mul_of_nonneg_left hX h_step_hyp_40776
  have matrix_linear_eq_lem_12402 : k ^ 2 * σ * (σ / T) ≤ (k * σ) ^ 2 := by
    have h1 : σ / T ≤ σ := div_le_self h_le_hyp_11494 hT
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) h_le_hyp_11494)
    linarith
  have hV : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) prop_fld_1538]
  have h_le_hyp_378 : M ^ 2 * Θ ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (1 : ℝ) ≤ Θ)) (sq_nonneg M)]
  have hV2 : 2 * (M * Θ) ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ M * Θ)]
  have hc : M * Θ * (13 / 8) + matrixDef_284 * (M ^ 2 * Θ + 1) + 1 ≤ ((matrixDef_284 + 5) * M * Θ) ^ 2 := by
    have e : ((matrixDef_284 + 5) * M * Θ) ^ 2 = (matrixDef_284 ^ 2 + 10 * matrixDef_284 + 25) * (M * Θ) ^ 2 := by ring
    rw [e]
    have hV4 : 4 ≤ (M * Θ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_378 hcR, mul_nonneg (sq_nonneg matrixDef_284) (sq_nonneg (M * Θ)),
      mul_le_mul_of_nonneg_left hV4 hcR]
  have h5 := mul_le_mul_of_nonneg_left hc hK2
  have hsum : (k * σ * a) ^ 2 ≤ (k * σ * ((matrixDef_284 + 5) * M * Θ)) ^ 2 := by
    linarith [h_le_hyp_14488, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, h5]
  have polynomial_rings_eq_lem_496 : 0 ≤ k * σ * ((matrixDef_284 + 5) * M * Θ) := by
    have : 0 ≤ (matrixDef_284 + 5) * M * Θ := mul_nonneg (mul_nonneg (by linarith) prop_fld_1538) (by linarith)
    exact mul_nonneg hK0.le this
  have core_arithmetic_eq_lem_23628 := core_arithmetic_le_lem_2638 polynomial_rings_eq_lem_496 hsum
  exact le_of_mul_le_mul_left core_arithmetic_eq_lem_23628 hK0

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_lem_1074 {k σ s T sq dg P n hi M Θ matrixDef_284 h_step_hyp_10594 L2 a b F : ℝ}
    (hk : 0 ≤ k) (h_ne_zero_hyp_1246 : σ = s * s) (hs : 1 ≤ s) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M)
    (hP0 : 0 ≤ P) (hn : n ≤ Θ) (core_arithmetic_le_lem_1142 : 0 ≤ n) (hΘ : 2 ≤ Θ) (hcR : 0 ≤ matrixDef_284) (h_le_hyp_4022 : 0 ≤ L2) (val_fld_5668 : L2 ≤ 1)
    (hb : b = (matrixDef_284 + 5) * M * Θ) (hQ : (10 * matrixDef_284 + 116) * Θ ≤ h_step_hyp_10594) (hF0 : 0 ≤ F)
    (hF : F ≤ k * σ * a + k * (4 + 5 * (σ / T))) (hab : a ≤ b)
    (h_le_hyp_14488 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      matrixDef_284 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    F ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg +
      h_step_hyp_10594 * M * (hi ^ 2 + M * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) := by
  have hs0 : 0 ≤ s := by linarith
  have hσ1 : 1 ≤ σ := by rw [h_ne_zero_hyp_1246]; exact one_le_mul_of_one_le_of_one_le hs hs
  have h_le_hyp_11494 : 0 ≤ σ := by linarith
  have val_fld_2864 : 0 < T := by linarith
  have prop_fld_1538 : 0 ≤ M := by linarith
  have hu0 : 0 ≤ σ / T := div_nonneg h_le_hyp_11494 val_fld_2864.le
  have h_eq_hyp_8482 : σ / T ≤ σ := div_le_self h_le_hyp_11494 hT
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg (by linarith) prop_fld_1538) (by linarith)
  have core_arithmetic_eq_lem_1694 : 0 ≤ k ^ 2 := sq_nonneg k
  have h_le_hyp_14364 : 0 ≤ k ^ 2 * σ := mul_nonneg core_arithmetic_eq_lem_1694 h_le_hyp_11494
  have h_step_hyp_61424 : 0 ≤ k ^ 2 * σ * s := mul_nonneg h_le_hyp_14364 hs0
  have h_mem_hyp_2608 : 0 ≤ k ^ 2 * σ * (σ / T) := mul_nonneg h_le_hyp_14364 hu0
  have e1 : k ^ 2 * σ ≤ k ^ 2 * σ * s := le_mul_of_one_le_right h_le_hyp_14364 hs
  have h_sqrt_le_hyp_84 : 1 ≤ σ * s := one_le_mul_of_one_le_of_one_le hσ1 hs
  have e2 : k ^ 2 ≤ k ^ 2 * σ * s := by linarith [mul_le_mul_of_nonneg_left h_sqrt_le_hyp_84 core_arithmetic_eq_lem_1694]
  have matrix_linear_eq_lem_9940 : k ^ 2 * (σ / T) ≤ k ^ 2 * σ * (σ / T) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right core_arithmetic_eq_lem_1694 hσ1) hu0
  have matrix_linear_eq_lem_662 : k ^ 2 * (σ / T) ^ 2 ≤ k ^ 2 * σ * (σ / T) := by
    have h : (σ / T) ^ 2 ≤ σ * (σ / T) := by linarith [mul_le_mul_of_nonneg_right h_eq_hyp_8482 hu0]
    linarith [mul_le_mul_of_nonneg_left h core_arithmetic_eq_lem_1694]
  have h1 : F ^ 2 ≤ (k * σ * a + k * (4 + 5 * (σ / T))) ^ 2 := pow_le_pow_left₀ hF0 hF 2
  have h2 : (k * σ * a) * (k * (4 + 5 * (σ / T))) ≤ (k * σ * b) * (k * (4 + 5 * (σ / T))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (mul_nonneg hk h_le_hyp_11494))
      (mul_nonneg hk (by linarith))
  have h3 := mul_le_mul_of_nonneg_left e1 polynomial_rings_eq_lem_496
  have h_card_le_hyp_364 : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) prop_fld_1538]
  have hM2 : 1 ≤ M ^ 2 := by linarith [mul_le_mul hM hM zero_le_one prop_fld_1538]
  have h_le_hyp_3814 : 1 ≤ M ^ 2 * Θ := by linarith [mul_le_mul hM2 (by linarith : (1 : ℝ) ≤ Θ) zero_le_one (sq_nonneg M)]
  have h_le_hyp_6800 : M * Θ ≤ M ^ 2 * Θ := by
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left prop_fld_1538 hM) (by linarith : (0 : ℝ) ≤ Θ)]
  have c1 : 2 * P * n * L2 ≤ h_step_hyp_10594 * M := by
    have h_mem_hyp_3346 : P * n ≤ M * Θ := mul_le_mul hP hn core_arithmetic_le_lem_1142 (by linarith)
    have h := mul_le_mul_of_nonneg_right hQ prop_fld_1538
    linarith [mul_le_of_le_one_right (mul_nonneg hP0 core_arithmetic_le_lem_1142) val_fld_5668, mul_nonneg hcR (mul_nonneg prop_fld_1538 (by linarith : (0 : ℝ) ≤ Θ))]
  have c2 : matrixDef_284 * (M ^ 2 * Θ + 1) + 8 * b + 16 ≤ h_step_hyp_10594 * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hQ (sq_nonneg M)
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left h_le_hyp_3814 hcR, mul_le_mul_of_nonneg_left h_le_hyp_6800 hcR]
  have matrix_linear_eq_lem_12938 : 10 * b + 66 ≤ h_step_hyp_10594 * M := by
    have h := mul_le_mul_of_nonneg_right hQ prop_fld_1538
    rw [hb]
    linarith [mul_nonneg hcR (mul_nonneg prop_fld_1538 (by linarith : (0 : ℝ) ≤ Θ))]
  have f1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg hi)
  have f2 := mul_le_mul_of_nonneg_right c2 h_step_hyp_61424
  have linear_recurrence_eq_lem_228 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_12938 h_mem_hyp_2608
  linarith [h1, h2, h3, h_le_hyp_14488, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, f1, f2, linear_recurrence_eq_lem_228]

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs966.ConvexMeasureNs1058
