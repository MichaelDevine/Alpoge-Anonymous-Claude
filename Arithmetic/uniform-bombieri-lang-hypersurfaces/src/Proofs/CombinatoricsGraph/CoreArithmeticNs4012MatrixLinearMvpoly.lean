import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs4012MvpolyPolyNe
import Proofs.AbelianHeights.ADefsMatrixLinearNs104

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

open Complex Set Filter Topology Metric

noncomputable def matrix_linear_prop_of_mvpoly_poly_lem_2 (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def combinatoricsGraphDef_474 (r : ℝ) (n j : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ))

noncomputable def sumDef_228 (r : ℝ) (n j : ℕ) (s : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ m ∈ Finset.range n, (s / combinatoricsGraphDef_474 r n j) ^ m

noncomputable def sumDef_530 (φ : ℂ → ℂ) (r : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, φ (combinatoricsGraphDef_474 r n j) * sumDef_228 r n j s

theorem combinatorics_graph_lt_lem_366 (r : ℝ) (n j : ℕ) : combinatoricsGraphDef_474 r n j = (r : ℂ) * matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j := by
  rw [combinatoricsGraphDef_474, matrix_linear_prop_of_mvpoly_poly_lem_2, ← Complex.exp_nat_mul]; congr 2; ring

theorem norm_lt_lem_40 {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (matrix_linear_prop_of_mvpoly_poly_lem_2 n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem norm_lt_lem_48 {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j‖ = 1 := by
  rw [norm_pow, (norm_lt_lem_40 hn).norm'_eq_one hn.ne', one_pow]

theorem norm_lt_lem_22 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖combinatoricsGraphDef_474 r n j‖ = r := by
  rw [combinatorics_graph_lt_lem_366, norm_mul, norm_lt_lem_48 hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem combinatorics_graph_eq_lem_3486 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j < n) (hk : k < n) :
    sumDef_228 r n j (combinatoricsGraphDef_474 r n k) = if j = k then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hω := norm_lt_lem_40 hn
  have h_step_hyp_2520 : matrix_linear_prop_of_mvpoly_poly_lem_2 n ≠ 0 := hω.ne_zero hn.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sumDef_228, combinatorics_graph_lt_lem_366, combinatorics_graph_lt_lem_366]
  have hq : (r : ℂ) * matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ k / ((r : ℂ) * matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j) = matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ k / matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j := by
    field_simp
  rw [hq]
  split_ifs with hjk
  · subst hjk
    have : matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j / matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j = 1 := div_self (pow_ne_zero _ h_step_hyp_2520)
    rw [this]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have coeff_ne_zero_of_val_lem : matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ k / matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (pow_ne_zero _ h_step_hyp_2520)] at h
      exact hjk (hω.pow_inj hk hj h).symm
    rw [geom_sum_eq coeff_ne_zero_of_val_lem]
    have deriv_coeff_nat_deg_le_lem_6 : (matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ k / matrix_linear_prop_of_mvpoly_poly_lem_2 n ^ j) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [deriv_coeff_nat_deg_le_lem_6]; simp

theorem combinatorics_graph_eq_lem_2292 (φ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    sumDef_530 φ r n (combinatoricsGraphDef_474 r n k) = φ (combinatoricsGraphDef_474 r n k) := by
  rw [sumDef_530, Finset.sum_eq_single k]
  · rw [combinatorics_graph_eq_lem_3486 hr hn hk hk, if_pos rfl, mul_one]
  · intro j hj hjk
    rw [combinatorics_graph_eq_lem_3486 hr hn (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem norm_le_lem_180 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B) : ‖sumDef_228 r n j s‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sumDef_228, norm_mul]
  have h1 : ‖∑ m ∈ Finset.range n, (s / combinatoricsGraphDef_474 r n j) ^ m‖ ≤ n * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range n, ‖(s / combinatoricsGraphDef_474 r n j) ^ m‖ ≤ B := by
      intro m hm
      rw [norm_pow, norm_div, norm_lt_lem_22 hr hn]; exact hB m (Finset.mem_range.1 hm)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ m ∈ Finset.range n, (s / combinatoricsGraphDef_474 r n j) ^ m‖ ≤ 1 / (n : ℝ) * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

theorem norm_le_lem_176 (φ : ℂ → ℂ) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B)
    (coreArithmeticDef_2740 : ∀ j : ℕ, j < n → ‖φ (combinatoricsGraphDef_474 r n j)‖ ≤ ε) : ‖sumDef_530 φ r n s‖ ≤ n * ε * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 hn)
  rw [sumDef_530]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range n, ‖φ (combinatoricsGraphDef_474 r n j) * sumDef_228 r n j s‖ ≤ ε * B := by
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (coreArithmeticDef_2740 j (Finset.mem_range.1 hj)) (norm_le_lem_180 hr hn j hB)
      (norm_nonneg _) (le_trans (norm_nonneg _) (coreArithmeticDef_2740 j (Finset.mem_range.1 hj)))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

namespace AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

open Complex Set Filter Topology Metric

theorem combinatorics_graph_exists_lem_108 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ^ n - (r : ℂ) ^ n = 0) :
    ∃ i < n, combinatoricsGraphDef_474 r n i = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (z / r) ^ n = 1 := by
    rw [div_pow, sub_eq_zero.1 hz, div_self (pow_ne_zero _ hr')]
  obtain ⟨i, hi, hω⟩ := (norm_lt_lem_40 hn).eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [combinatorics_graph_lt_lem_366, hω]; field_simp

theorem norm_le_lem_984 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsDiffOnDiffNormLePred := by
  intro φ M ε r n hn hr norm_le_lem_480 hε hd hM coreArithmeticDef_2740 s hs
  have h_step_hyp_24692 : ∀ j : ℕ, j < n → ‖φ (combinatoricsGraphDef_474 r n j)‖ ≤ ε := coreArithmeticDef_2740
  have prop_fld_1538 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r ≤ 1 := by linarith
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr.le hr1 hn.ne'
  set P : ℂ → ℂ := sumDef_530 φ r n with hP
  set sf : ℂ → ℂ := fun w => w ^ n - (r : ℂ) ^ n with polynomial_rings_eq_of_mvpoly_poly_lem_1140
  set g : ℂ → ℂ := fun w => φ w - P w with hg
  have h_eq_hyp_4996 : Differentiable ℂ P := by
    rw [hP]; unfold sumDef_530 sumDef_228; fun_prop
  have artin_galois_eq_lem_3870 : Differentiable ℂ sf := by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140]; fun_prop
  have polynomial_rings_eq_lem_148 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.mono ball_subset_closedBall).sub h_eq_hyp_4996.differentiableOn
  have matrix_linear_mem_lem_2216 : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [polynomial_rings_eq_lem_148]; exact hd.continuousOn.sub h_eq_hyp_4996.continuous.continuousOn
  have h_step_hyp_32854 : ∀ z, sf z = 0 → g z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := combinatorics_graph_exists_lem_108 hr hn hz
    simp only [hg, hP, combinatorics_graph_eq_lem_2292 φ hr hn hi, sub_self]
  have witt_subspace_eq_zero_lem_174 : ∀ z ∈ ball (0 : ℂ) 1, sf z = 0 → g z = 0 ∧ deriv sf z ≠ 0 := by
    intro z _ hz
    refine ⟨h_step_hyp_32854 z hz, ?_⟩
    have diff_deriv_eq_lem_12 : HasDerivAt sf ((n : ℂ) * z ^ (n - 1)) z := by
      rw [polynomial_rings_eq_of_mvpoly_poly_lem_1140]; exact (hasDerivAt_pow n z).sub_const _
    rw [diff_deriv_eq_lem_12.deriv]
    have h_step_hyp_21172 : z ≠ 0 := by
      rintro rfl
      have : (r : ℂ) ^ n = 0 := by simpa [polynomial_rings_eq_of_mvpoly_poly_lem_1140, zero_pow hn.ne'] using hz
      exact pow_ne_zero n (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) this
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ h_step_hyp_21172)
  have h_step_hyp_52550 : ∀ z : ℂ, ‖z‖ = 1 → 1 / 2 ≤ ‖sf z‖ := by
    intro z hz
    have h1 : ‖z ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖sf z‖ := norm_sub_norm_le _ _
    rw [norm_pow, hz, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    linarith
  have hout : ∀ z ∈ closure (ball (0 : ℂ) 1), z ∉ ball (0 : ℂ) 1 → sf z ≠ 0 := by
    intro z hz hz'
    rw [polynomial_rings_eq_lem_148, mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, not_lt] at hz'
    have := h_step_hyp_52550 z (le_antisymm hz hz')
    intro h0; rw [h0, norm_zero] at this; linarith
  have h_step_hyp_8570 := core_arithmetic_prop_of_diff_on_diff_lem isOpen_ball hgd artin_galois_eq_lem_3870 matrix_linear_mem_lem_2216 witt_subspace_eq_zero_lem_174 hout
  set C : ℝ := 2 * (M + n * ε * (1 / r) ^ (n - 1)) with hC
  have h_step_hyp_55820 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m : ℕ, m < n → (‖z‖ / r) ^ m ≤ (1 / r) ^ (n - 1) := by
    intro z hz m hm
    have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc (‖z‖ / r) ^ m ≤ (1 / r) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) m
      _ ≤ (1 / r) ^ (n - 1) := pow_le_pow_right₀ h1r (by omega)
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖mvpoly_poly_ne_zero_lem_320 g sf z‖ ≤ C := by
    intro z hz
    rw [hfr, mem_sphere, dist_zero_right] at hz
    have hs0 : sf z ≠ 0 := by
      have := h_step_hyp_52550 z hz; intro h0; rw [h0, norm_zero] at this; linarith
    rw [deriv_eq_zero_lem_118 hs0, norm_div]
    have h_ne_zero_hyp_186 : ‖g z‖ ≤ M + n * ε * (1 / r) ^ (n - 1) := by
      have h1 : ‖g z‖ ≤ ‖φ z‖ + ‖P z‖ := norm_sub_le _ _
      have h2 := hM z hz.le
      have h3 : ‖P z‖ ≤ n * ε * (1 / r) ^ (n - 1) :=
        norm_le_lem_176 φ hr hn (h_step_hyp_55820 z hz.le) h_step_hyp_24692
      linarith
    have log_height_finrank_log_le_lem_8 := h_step_hyp_52550 z hz
    rw [div_le_iff₀ (by linarith), hC]
    nlinarith [norm_nonneg (g z)]
  have h_mem_hyp_3698 : s ∈ closure (ball (0 : ℂ) 1) := by
    rw [polynomial_rings_eq_lem_148, mem_closedBall, dist_zero_right]; linarith
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h_step_hyp_8570 supp_coeff_le_of_mvpoly_poly_lem_80 h_mem_hyp_3698
  have h_step_hyp_27416 : φ s = P s + sf s * mvpoly_poly_ne_zero_lem_320 g sf s := by
    rw [diff_on_diff_deriv_ne_zero_lem (h_step_hyp_32854 s)]; simp [hg]
  have hPs : ‖P s‖ ≤ n * ε * 1 := by
    refine norm_le_lem_176 φ hr hn (fun m _ => ?_) h_step_hyp_24692
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hr]; exact hs)
  have h_norm_le_hyp_154 : ‖sf s‖ ≤ 2 * r ^ n := by
    have h1 : ‖sf s‖ ≤ ‖s ^ n‖ + ‖(r : ℂ) ^ n‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    have : ‖s‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
    linarith
  have h_eq_hyp_322 : r ^ n * (1 / r) ^ (n - 1) = r := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (r ^ k) r, mul_assoc, ← mul_pow,
      mul_one_div_cancel hr.ne', one_pow, mul_one]
  have mvpoly_poly_tot_deg_le_lem_206 : ‖sf s * mvpoly_poly_ne_zero_lem_320 g sf s‖ ≤ 2 * r ^ n * C := by
    rw [norm_mul]; exact mul_le_mul h_norm_le_hyp_154 hq (norm_nonneg _) (by positivity)
  have matrix_linear_eq_lem_5150 : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * r := by
    have : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * (r ^ n * (1 / r) ^ (n - 1)) := by
      rw [hC]; ring
    rw [this, h_eq_hyp_322]
  rw [h_step_hyp_27416]
  have hfin : (n : ℝ) * ε + (4 * M * r ^ n + 4 * n * ε * r) ≤ 5 * n * ε + 4 * M * r ^ n := by
    have : 4 * (n : ℝ) * ε * r ≤ 4 * n * ε := by
      have h0 : 0 ≤ 4 * (n : ℝ) * ε := by positivity
      nlinarith
    linarith
  calc ‖P s + sf s * mvpoly_poly_ne_zero_lem_320 g sf s‖ ≤ ‖P s‖ + ‖sf s * mvpoly_poly_ne_zero_lem_320 g sf s‖ := norm_add_le _ _
    _ ≤ n * ε * 1 + 2 * r ^ n * C := add_le_add hPs mvpoly_poly_tot_deg_le_lem_206
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by rw [matrix_linear_eq_lem_5150, mul_one]; exact hfin

end AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012

namespace AbelianHeightsNs446.MatrixLinearNs1640

theorem combinatorics_graph_eq_lem_1968 : AbelianHeightsNs446.MatrixLinearNs1640.A.IsDiffOnDiffNormLePred := AbelianHeightsNs446.MatrixLinearNs1640.CoreArithmeticNs4012.norm_le_lem_984

end AbelianHeightsNs446.MatrixLinearNs1640
