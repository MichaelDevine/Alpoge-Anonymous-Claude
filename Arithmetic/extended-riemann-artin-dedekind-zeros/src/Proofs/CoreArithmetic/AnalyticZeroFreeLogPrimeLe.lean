module

public import Proofs.ZetaLSeries.AnalyticZeroFreeLogPrime

@[expose] public section

namespace AnalyticZeroFree

open Real Filter Topology

noncomputable def IsLogPrimeLePred (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then Real.log n * (n : ℝ) ^ (-(1 + ε)) else 0

theorem log_le_lem_1056 (ε : ℝ) (n : ℕ) : 0 ≤ IsLogPrimeLePred ε n := by
  unfold IsLogPrimeLePred
  split_ifs with hn
  · exact mul_nonneg (Real.log_natCast_nonneg n) (by positivity)
  · exact le_rfl

theorem core_arithmetic_eq_lem_17756 {ε : ℝ} (hε : 0 < ε) : Summable (IsLogPrimeLePred ε) := by
  have hs : Summable (fun n : ℕ => (2 / ε) * (n : ℝ) ^ (-(1 + ε / 2))) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
  refine Summable.of_nonneg_of_le (log_le_lem_1056 ε) (fun n => ?_) hs
  unfold IsLogPrimeLePred
  split_ifs with hn
  · have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast hn.pos
    have diff_on_diff_exists_lem_8 : Real.log n ≤ (n :  ℝ) ^ (ε / 2) / (ε / 2) :=
      Real.log_le_rpow_div core_arithmetic_le_lem_1142.le (by linarith)
    calc Real.log n * (n : ℝ) ^ (-(1  + ε))
        ≤ (n : ℝ) ^ (ε / 2) / (ε /    2) * (n : ℝ) ^ (-(1 + ε)) :=
          mul_le_mul_of_nonneg_right  diff_on_diff_exists_lem_8 (by positivity)
      _ = (2 / ε) * (n : ℝ) ^ (-(1    + ε / 2)) := by
          have e : (n : ℝ) ^ (ε /     2) * (n : ℝ) ^ (-(1 + ε)) = (n : ℝ) ^ (-(1 + ε / 2)) := by
            rw [← Real.rpow_add core_arithmetic_le_lem_1142]
            ring_nf
          rw [← e]
          ring
  · positivity

theorem log_prime_prop_of_sum_lem (ε : ℝ) :
    ((∑' n, IsLogPrimeLePred ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, IsLogPrimeLePred ε n = ∑' p : Nat.Primes, Real.log p * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by by_contra h; exact hn (by simp only [Set.mem_ofPred_eq] at h; simp [IsLogPrimeLePred, h]))]
    exact tsum_congr fun p => by simp [IsLogPrimeLePred, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

theorem sum_eventually_lem_20 :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∑' n, IsLogPrimeLePred ε n ≤ C / ε := by
  obtain ⟨h, hh, hsum⟩ := riemann_zeta_deriv_eq_of_analytic_abs_lem
  obtain ⟨R, hR, hR'⟩ := riemann_zeta_deriv_eventually_lem
  set K := ‖R 1 - h 1‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hc : ContinuousAt (fun w => R w - h w) 1 :=
    hR.continuousAt.sub (hh 1 (by norm_num)).continuousAt
  have h_step_hyp_47996 : ∀ᶠ w in 𝓝 (1 : ℂ), ‖R w - h w‖ < K :=
    hc.norm.eventually (eventually_lt_nhds (by linarith))
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
        (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [Set.mem_compl_singleton_iff, Ne, ← Complex.ofReal_one, Complex.ofReal_inj]
      have : (0 : ℝ) < ε := hε
      linarith
  refine ⟨1 + K, by positivity, ?_⟩
  filter_upwards [hw.eventually (hR'.and (h_step_hyp_47996.filter_mono nhdsWithin_le_nhds)),
    self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with ε ⟨heq, hb⟩ hε prop_fld_734
  have hε0 : (0 : ℝ) < ε := hε
  have h_step_hyp_59882 : ε < 1 := prop_fld_734
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with h_step_hyp_24272
  have core_arithmetic_eq_of_has_deriv_lem_2 : 1 < w.re := by
    rw [h_step_hyp_24272, Complex.ofReal_re]
    linarith
  have h_lt_hyp_1256 : w - 1 = (ε : ℂ) := by
    rw [h_step_hyp_24272]
    push_cast
    ring
  have key : ((∑' n, IsLogPrimeLePred ε n : ℝ) : ℂ) = 1 / (ε : ℂ) + (R w - h w) := by
    rw [log_prime_prop_of_sum_lem, hsum w core_arithmetic_eq_of_has_deriv_lem_2, heq, h_lt_hyp_1256]
    ring
  have hinv : ‖1 / (ε : ℂ)‖ = 1 / ε := by
    rw [norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
  calc ∑' n, IsLogPrimeLePred ε n ≤ ‖((∑' n, IsLogPrimeLePred ε n : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact le_abs_self _
    _ = ‖1 / (ε : ℂ) + (R w - h w)‖ := by rw [key]
    _ ≤ ‖1 / (ε : ℂ)‖ + ‖R w - h w‖ := norm_add_le _ _
    _ ≤ 1 / ε + K := by rw [hinv]; exact add_le_add_right hb.le _
    _ ≤ (1 + K) / ε := by
        rw [add_div]
        refine add_le_add_right ((le_div_iff₀ hε0).mpr ?_) _
        nlinarith

end AnalyticZeroFree
