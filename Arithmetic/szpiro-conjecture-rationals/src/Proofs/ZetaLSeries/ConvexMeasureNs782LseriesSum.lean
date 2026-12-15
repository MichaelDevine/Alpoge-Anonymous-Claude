module

public import Proofs.ConvexMeasure.ConvexMeasureNs782ConvexMeasureNe
import Mathlib.NumberTheory.LSeries.Dirichlet

public section

namespace Corollaries.ConvexMeasureNs782

open ArithmeticFunction

private noncomputable def lseriesSumDef (n : ℕ) : ℝ := (moebius n : ℝ) / (n : ℝ) ^ 10

private lemma lseries_abs_sum_eq_lem : LSeries 1 10 = ((∑' n : ℕ, 1 / (n : ℝ) ^ 10 : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn]
    push_cast
    simp

private lemma lseries_sum_eq_lem_2 :
    LSeries (fun n => (moebius n : ℂ)) 10 = ((∑' n, lseriesSumDef n : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [lseriesSumDef]
  · rw [LSeries.term_of_ne_zero hn, lseriesSumDef]
    push_cast
    simp

private lemma sum_eq_lem_2358 : ∑' n : ℕ, 1 / (n : ℝ) ^ 10 = sumDef_466 := by
  rw [(Real.summable_one_div_nat_pow.2 (by norm_num)).tsum_eq_zero_add, sumDef_466]
  simp

private lemma sum_eq_lem_184 : sumDef_466 * ∑' n, lseriesSumDef n = 1 := by
  have h := LSeries_one_mul_Lseries_moebius (s := 10) (by norm_num)
  rw [lseries_abs_sum_eq_lem, lseries_sum_eq_lem_2, sum_eq_lem_2358] at h
  exact_mod_cast h


private lemma abs_le_lem_562 (n : ℕ) : |lseriesSumDef n| ≤ 1 / (n : ℝ) ^ 10 := by
  rw [lseriesSumDef, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 10)]
  gcongr
  exact_mod_cast abs_moebius_le_one

private lemma zeta_lseries_le_lem_8 : Summable lseriesSumDef :=
  (Real.summable_one_div_nat_pow.2 (by norm_num)).of_norm_bounded abs_le_lem_562

private lemma zeta_lseries_le_lem_14 {e : ℝ} (he : 0 < e) :
    1 / (e + 1) ^ 10 ≤ 1 / e ^ 9 - 1 / (e + 1) ^ 9 := by
  have key : e ^ 9 * (e + 2) ≤ (e + 1) ^ 10 := by
    have : (e + 1) ^ 10 = e ^ 9 * (e + 2) + (8 * e ^ 9 + 45 * e ^ 8 + 120 * e ^ 7 + 210 * e ^ 6 +
        252 * e ^ 5 + 210 * e ^ 4 + 120 * e ^ 3 + 45 * e ^ 2 + 10 * e + 1) := by ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  nlinarith [pow_pos he 9, pow_pos (by linarith : (0 : ℝ) < e + 1) 9]

private lemma sum_le_lem_1238 {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  calc ∑ k ∈ Finset.range N, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10
      ≤ ∑ k ∈ Finset.range N, (1 / ((M : ℝ) + k) ^ 9 - 1 / ((M : ℝ) + (k + 1 : ℕ)) ^ 9) := by
        refine Finset.sum_le_sum fun k _ => ?_
        push_cast
        rw [show (k : ℝ) + (M + 1) = M + k + 1 by ring, show (M : ℝ) + (k + 1) = M + k + 1 by ring]
        exact zeta_lseries_le_lem_14 (by positivity)
    _ = 1 / (M : ℝ) ^ 9 - 1 / ((M : ℝ) + N) ^ 9 := by
        rw [Finset.sum_range_sub' (fun k : ℕ => 1 / ((M : ℝ) + k) ^ 9)]
        simp
    _ ≤ 1 / (M : ℝ) ^ 9 := sub_le_self _ (by positivity)

private lemma abs_sum_le_lem_194 {M : ℕ} (hM : 1 ≤ M) :
    |∑' k, lseriesSumDef (k + (M + 1))| ≤ 1 / (M : ℝ) ^ 9 := by
  have hb : Summable fun k : ℕ => 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 10) (M + 1)).2
      (Real.summable_one_div_nat_pow.2 (by norm_num))
  have ha : Summable fun k => lseriesSumDef (k + (M + 1)) :=
    (summable_nat_add_iff (f := lseriesSumDef) (M + 1)).2 zeta_lseries_le_lem_8
  have h_step_hyp_49306 : ∑' k : ℕ, 1 / ((k + (M + 1) : ℕ) : ℝ) ^ 10 ≤ 1 / (M : ℝ) ^ 9 :=
    Real.tsum_le_of_sum_range_le (fun _ => by positivity) (sum_le_lem_1238 hM)
  have hab (k : ℕ) := abs_le.1 (abs_le_lem_562 (k + (M + 1)))
  rw [abs_le]
  constructor
  · have := hb.neg.tsum_le_tsum (fun k => (hab k).1) ha
    rw [tsum_neg] at this
    linarith
  · linarith [ha.tsum_le_tsum (fun k => (hab k).2) hb]

theorem sum_eq_lem_486 : IsAbsSumLePred14 := by
  intro M hM
  have hS : 1 / sumDef_466 = ∑' n, lseriesSumDef n :=
    (eq_one_div_of_mul_eq_one_right sum_eq_lem_184).symm
  have hsplit := zeta_lseries_le_lem_8.sum_add_tsum_nat_add (M + 1)
  have h_card_eq_hyp_50 : ∑ d ∈ Finset.Icc 1 M, (moebius d : ℝ) / (d : ℝ) ^ 10 =
      ∑ d ∈ Finset.range (M + 1), lseriesSumDef d := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M)]
    simp [lseriesSumDef]
    rfl
  rw [h_card_eq_hyp_50, hS, ← hsplit, sub_add_cancel_left, abs_neg]
  exact abs_sum_le_lem_194 hM

end Corollaries.ConvexMeasureNs782
