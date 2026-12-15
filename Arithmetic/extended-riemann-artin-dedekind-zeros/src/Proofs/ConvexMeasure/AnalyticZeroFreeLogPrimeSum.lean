module

public import Proofs.ConvexMeasure.AnalyticZeroFreePadicLogPrime
public import Proofs.ConvexMeasure.AnalyticZeroFreeIntegrableNormLt

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology

theorem log_prime_prop_of_sum_integral_lem_2 {w : ℂ} (hw : 1 < w.re) :
    ∫ t in Set.Ioi (0 : ℝ), (primeSumDef_8 (exp t) : ℂ) * Complex.exp (-w * t) =
      (w ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) := by
  have hw0 : 0 < w.re := by linarith
  set F : ℕ → ℝ → ℂ := fun n t => if n.Prime then
    ((log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t) else 0 with hF
  have hint : ∀ n, Integrable (F n) (volume.restrict (Set.Ioi 0)) := by
    intro n
    by_cases hn : n.Prime
    · have h := (integrable_eq_lem_58 (log_natCast_nonneg n) hw0).const_mul (log n : ℂ)
      refine h.congr (Eventually.of_forall fun t => ?_)
      simp only [hF, hn, ↓reduceIte]
      push_cast
      ring
    · simp only [hF, hn, ↓reduceIte]
      exact integrable_zero _ _ _
  have hnorm : ∀ n, ∫ t, ‖F n t‖ ∂(volume.restrict (Set.Ioi 0)) =
      if n.Prime then log n * rexp (-(w.re * log n)) / w.re ^ 2 else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have matrix_linear_exists_lem_288 : ∀ t : ℝ, ‖((log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t)‖ =
          log n * (max (t - log n) 0 * rexp (-(w.re * t))) := by
        intro t
        rw [norm_mul, integrable_norm_lt_lem, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (log_natCast_nonneg n) (le_max_right _ _)), mul_assoc]
      simp_rw [matrix_linear_exists_lem_288]
      rw [integral_const_mul, integral_eq_lem_382 (log_natCast_nonneg n) hw0]
      ring
    · simp [hF, hn]
  have hsum : Summable fun n => ∫ t, ‖F n t‖ ∂(volume.restrict (Set.Ioi 0)) := by
    simp_rw [hnorm]
    refine ((convex_measure_eq_lem_2828 hw).div_const (w.re ^ 2)).of_nonneg_of_le
      (fun n => ?_) (fun n => ?_)
    · split_ifs
      · exact div_nonneg (mul_nonneg (log_natCast_nonneg n) (exp_pos _).le) (sq_nonneg _)
      · exact le_rfl
    · split_ifs with hn
      · apply le_of_eq
        rw [rpow_def_of_pos (by exact_mod_cast hn.pos)]
        ring_nf
      · exact div_nonneg (mul_nonneg (log_natCast_nonneg n)
          (rpow_nonneg (Nat.cast_nonneg n) _)) (sq_nonneg _)
  have hex := integral_tsum_of_summable_integral_norm hint hsum
  have matrix_linear_exists_lem_288 : ∀ t : ℝ, ∑' n, F n t = (primeSumDef_8 (exp t) : ℂ) * Complex.exp (-w * t) := by
    intro t
    obtain ⟨N, hN⟩ := exists_nat_gt (exp t)
    have hz : ∀ n ∉ Finset.Ioc 0 N, F n t = 0 := by
      intro n hn
      simp only [hF]
      split_ifs with hp
      · have hn1 : N < n := by
          simp only [Finset.mem_Ioc, not_and, not_le] at hn
          exact hn hp.pos
        have hlt : t < log n := by
          rw [lt_log_iff_exp_lt (by exact_mod_cast hp.pos)]
          have h1 : (N : ℝ) < n := by exact_mod_cast hn1
          linarith
        rw [max_eq_right (by linarith), mul_zero, Complex.ofReal_zero, zero_mul]
      · rfl
    rw [tsum_eq_sum hz, sum_mem_lem_432 (N := N) (by linarith), Complex.ofReal_sum,
      Finset.sum_mul, IsPadicValLogPrimeLtPred, Finset.sum_filter]
  have h_mem_hyp_2390 : ∀ n, ∫ t, F n t ∂(volume.restrict (Set.Ioi 0)) =
      if n.Prime then (log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹ else 0 := by
    intro n
    by_cases hn : n.Prime
    · simp only [hF, hn, ↓reduceIte]
      have h_step_hyp_36812 : ∀ t : ℝ, ((log n * max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t) =
          (log n : ℂ) * (((max (t - log n) 0 : ℝ) : ℂ) * Complex.exp (-w * t)) :=
        fun t => by push_cast; ring
      simp_rw [h_step_hyp_36812]
      rw [integral_const_mul, integral_eq_lem_206 (log_natCast_nonneg n) hw0]
      have core_arithmetic_le_lem_1142 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne_zero
      rw [Complex.cpow_def_of_ne_zero core_arithmetic_le_lem_1142, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log (Nat.cast_nonneg n), mul_comm _ (-w)]
      ring
    · simp [hF, hn]
  calc ∫ t in Set.Ioi (0 : ℝ), (primeSumDef_8 (exp t) : ℂ) * Complex.exp (-w * t)
      = ∫ t in Set.Ioi (0 : ℝ), ∑' n, F n t := by simp_rw [matrix_linear_exists_lem_288]
    _ = ∑' n, ∫ t in Set.Ioi (0 : ℝ), F n t := hex.symm
    _ = ∑' n : ℕ, if n.Prime then (log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹ else 0 :=
        tsum_congr h_mem_hyp_2390
    _ = ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) * (w ^ 2)⁻¹ :=
        (prime_prop_of_sum_lem_4 fun n => (log n : ℂ) * (n : ℂ) ^ (-w) * (w ^ 2)⁻¹).symm
    _ = (w ^ 2)⁻¹ * ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-w) := by
        rw [tsum_mul_right, mul_comm]

end AnalyticZeroFree
