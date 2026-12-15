module
public import Proofs.MatrixLinear.CorollariesLseriesDiffLt

@[expose] public section

namespace Corollaries

open Real Filter

private lemma core_arithmetic_le_lem_5650 :
    ∀ᶠ x : ℝ in atTop, log (x + 1) ≤ x / 8 ∧ 2 * √x * log x ≤ x / 8 := by
  have hsq : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ 1 / 16 * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num)
  have coreArithmeticDef_2274 : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ 1 / 16 * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by norm_num)
  have hshift : ∀ᶠ x : ℝ in atTop, ‖log (x + 1)‖ ≤ 1 / 16 * ‖x + 1‖ :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually coreArithmeticDef_2274
  filter_upwards [hsq, hshift, eventually_ge_atTop (1 : ℝ)] with x h1 h2 hx
  have hx0 : 0 ≤ x := by linarith
  constructor
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + 1)] at h2
    have := le_abs_self (log (x + 1))
    linarith
  · rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg x)] at h1
    have hl := le_abs_self (log x)
    have hs := Real.sqrt_nonneg x
    have hss : √x * √x = x := Real.mul_self_sqrt hx0
    nlinarith

private lemma core_arithmetic_le_lem_2042 :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ, (n : ℝ) / 4 - b ≤ Chebyshev.theta n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 core_arithmetic_le_lem_5650
  have hmax : 0 ≤ max N 0 := le_max_right _ _
  refine ⟨max N 0 / 4, div_nonneg hmax (by norm_num), fun n => ?_⟩
  rcases le_or_gt N n with h | h
  · obtain ⟨h1, h2⟩ := hN n h
    have ht := Chebyshev.theta_ge n
    have diff_on_diff_exists_lem_8 := Real.log_two_gt_d9
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  · have := Chebyshev.theta_nonneg (n : ℝ)
    have : N ≤ max N 0 := le_max_left _ _
    linarith

theorem core_arithmetic_eq_lem_3236 : IsPrimeExistsPred100 := by
  obtain ⟨b, hb, hθ⟩ := core_arithmetic_le_lem_2042
  have h_log_eq_hyp_6 : 0 < log 2 := log_pos one_lt_two
  refine ⟨4 + (4 * b + 1) / log 2, fun M hM => ?_⟩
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
  have hbound := hθ (l - 1)
  rw [hcast] at hbound h_sum_mem_hyp_130
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_le_hyp_3986 : 0 ≤ log M := log_nonneg hM1
  have h_log_hyp_180 : log M ≤ log (2 * M) := log_le_log (by linarith) (by linarith)
  have h_le_hyp_8600 : log 2 ≤ log (2 * M) := log_le_log (by norm_num) (by linarith)
  have h_eq_hyp_322 : (4 * b + 1) / log 2 * log 2 ≤ (4 * b + 1) / log 2 * log (2 * M) :=
    mul_le_mul_of_nonneg_left h_le_hyp_8600 (div_nonneg (by linarith) h_log_eq_hyp_6.le)
  rw [div_mul_cancel₀ _ h_log_eq_hyp_6.ne'] at h_eq_hyp_322
  have matrix_linear_eq_lem_5150 : (4 + (4 * b + 1) / log 2) * log (2 * M) =
      4 * log (2 * M) + (4 * b + 1) / log 2 * log (2 * M) := by ring
  linarith

end Corollaries
