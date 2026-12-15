module
public import Proofs.AbelianHeights.CorollariesAbelianHeights750

@[expose] public section

namespace Corollaries

open Real

private lemma core_arithmetic_le_lem_1944 {x : ℝ} (hx : 2 ^ 24 ≤ x) :
    log (x + 1) ≤ x / 8 ∧ 2 * √x * log x ≤ x / 8 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  set t := √(√x) with ht
  have hs : √x = t ^ 2 := by rw [ht, sq_sqrt (sqrt_nonneg x)]
  have h_le_hyp_7894 : x = t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← hs, sq_sqrt hx0.le]
  have h_le_hyp_4286 : 64 ≤ t := by
    rw [ht, le_sqrt (by norm_num) (sqrt_nonneg x), le_sqrt (by norm_num) hx0.le]
    norm_num at hx ⊢
    linarith
  have h_lt_hyp_462 : 0 < t := by linarith
  have h_log_hyp_156 : log t ≤ t - 1 := log_le_sub_one_of_pos h_lt_hyp_462
  have h_log_hyp_534 : log x = 4 * log t := by rw [h_le_hyp_7894, log_pow]; norm_num
  have h_log_eq_hyp_6 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  constructor
  · have h1 : log (x + 1) ≤ log (2 * x) :=
      log_le_log (by linarith) (by linarith)
    have h2 : log (2 * x) = log 2 + log x := log_mul (by norm_num) hx0.ne'
    have h3 : 1 + 4 * t ≤ t ^ 4 / 8 := by nlinarith [mul_le_mul h_le_hyp_4286 h_le_hyp_4286 (by norm_num) h_lt_hyp_462.le]
    rw [h_le_hyp_7894] at h1 h2 ⊢
    rw [h_le_hyp_7894] at h_log_hyp_534
    linarith
  · rw [hs, h_log_hyp_534]
    have polynomial_rings_eq_lem_2624 : 0 ≤ t ^ 2 := sq_nonneg t
    have h1 : 2 * t ^ 2 * (4 * log t) ≤ 2 * t ^ 2 * (4 * t) := by
      have : 4 * log t ≤ 4 * t := by linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : 2 * t ^ 2 * (4 * t) ≤ t ^ 4 / 8 := by
      have : 64 * t ^ 3 ≤ t * t ^ 3 := mul_le_mul_of_nonneg_right h_le_hyp_4286 (by positivity)
      nlinarith
    rw [h_le_hyp_7894]
    linarith

private lemma abs_le_lem_2166 (n : ℕ) : (n : ℝ) / 4 - 2 ^ 22 ≤ Chebyshev.theta n := by
  rcases le_or_gt ((2 : ℝ) ^ 24) n with h | h
  · obtain ⟨h1, h2⟩ := core_arithmetic_le_lem_1944 h
    have ht := Chebyshev.theta_ge n
    have diff_on_diff_exists_lem_8 := Real.log_two_gt_d9
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  · have := Chebyshev.theta_nonneg (n : ℝ)
    linarith

theorem core_arithmetic_lt_lem_544 : IsAbelianHeightsEqPred844 := by
  have h_log_eq_hyp_6 : 0 < log 2 := log_pos one_lt_two
  have hC : 4 + (4 * 2 ^ 22 + 1) / log 2 ≤ ((abelianHeightsDef_312 : ℕ) : ℝ) := by
    have h_log_lt_hyp_42 : (0.69 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
    have hq : (4 * 2 ^ 22 + 1) / log 2 ≤ 2 ^ 26 - 4 := by
      rw [div_le_iff₀ h_log_eq_hyp_6]
      nlinarith
    unfold abelianHeightsDef_312
    push_cast
    linarith
  intro M hM
  have hex : ∃ p, p.Prime ∧ ¬ p ∣ M := by
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (M + 1)
    exact ⟨p, hpp, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩
  classical
  obtain ⟨combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_124⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, combinatorics_graph_ne_zero_lem_98, h_log_le_hyp_124, ?_⟩
  set l := Nat.find hex with hl
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := combinatorics_graph_ne_zero_lem_98.two_le
  have hdvd : primorial (l - 1) ∣ M := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd M (fun p hp => (Nat.prime_of_mem_primesLE hp).prime)
      (fun p hp => ?_)
    have matrix_linear_eq_lem_8968 : p < l := by have := Nat.le_of_mem_primesLE hp; omega
    have := Nat.find_min hex matrix_linear_eq_lem_8968
    by_contra hn
    exact this ⟨Nat.prime_of_mem_primesLE hp, hn⟩
  have hle : (primorial (l - 1) : ℝ) ≤ M := by
    exact_mod_cast Nat.le_of_dvd (by omega) hdvd
  have h_sum_mem_hyp_130 : Chebyshev.theta ((l - 1 : ℕ) : ℝ) ≤ log M := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    exact log_le_log (by exact_mod_cast primorial_pos _) hle
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbound := abs_le_lem_2166 (l - 1)
  rw [hcast] at hbound h_sum_mem_hyp_130
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_log_hyp_180 : log M ≤ log (2 * M) := log_le_log (by linarith) (by linarith)
  have h_le_hyp_8600 : log 2 ≤ log (2 * M) := log_le_log (by norm_num) (by linarith)
  have h_eq_hyp_322 : (4 * 2 ^ 22 + 1) / log 2 * log 2 ≤ (4 * 2 ^ 22 + 1) / log 2 * log (2 * M) :=
    mul_le_mul_of_nonneg_left h_le_hyp_8600 (div_nonneg (by norm_num) h_log_eq_hyp_6.le)
  rw [div_mul_cancel₀ _ h_log_eq_hyp_6.ne'] at h_eq_hyp_322
  have matrix_linear_eq_lem_5150 : (4 + (4 * 2 ^ 22 + 1) / log 2) * log (2 * M) =
      4 * log (2 * M) + (4 * 2 ^ 22 + 1) / log 2 * log (2 * M) := by ring
  have hfin : (4 + (4 * 2 ^ 22 + 1) / log 2) * log (2 * M) ≤
      ((abelianHeightsDef_312 : ℕ) : ℝ) * log (2 * M) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  linarith

end Corollaries
