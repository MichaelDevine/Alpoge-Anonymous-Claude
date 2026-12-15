import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.CoreArithmetic.DeductionExpNormExists
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart3
import Proofs.ConvexMeasure.DeductionNormLe326
import Proofs.ConvexMeasure.DeductionConvexMeasureEqPart4

namespace Deduction
namespace Core
namespace ConvexMeasureNs42

open Complex Filter Topology MeasureTheory

private lemma convex_measure_eq_zero_of_norm_lem_8 (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (n : ℕ) (hn : n ≤ 1) :
    c n = 0 := by
  have h : ArithmeticFunction.vonMangoldt n = 0 := by
    interval_cases n
    · simp
    · exact ArithmeticFunction.vonMangoldt_apply_one
  have h' := hc n
  rw [h, mul_zero] at h'
  exact norm_le_zero_iff.mp h'

private lemma lseries_norm_le_lem_8 (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term c s n‖ ≤
      max K 0 * ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with h
  · simp
  · rw [← mul_div_assoc]
    gcongr
    rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (hc n).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ArithmeticFunction.vonMangoldt_nonneg)

private lemma lseries_norm_eq_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) :
    Summable (fun n => ‖LSeries.term c 2 n‖) := by
  have hΛ : Summable
      (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (lseries_norm_le_lem_8 c K hc 2) (hΛ.mul_left _)

private lemma lseries_norm_eq_lem_2 (c : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term c (2 + t * I) n‖ = ‖LSeries.term c 2 n‖ := by
  simp [LSeries.norm_term_eq]

private lemma lseries_cont_eq_lem (c : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term c (2 + t * I) n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    refine continuous_const.div
      (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn))) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [hn]

private lemma lseries_cont_eq_of_norm_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) :
    Continuous (fun t : ℝ => LSeries c (2 + t * I)) :=
  continuous_tsum (lseries_cont_eq_lem c) (lseries_norm_eq_lem c K hc)
    (fun n t => (lseries_norm_eq_lem_2 c n t).le)

private lemma lseries_norm_sum_le_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (t : ℝ) :
    ‖LSeries c (2 + t * I)‖ ≤ ∑' n, ‖LSeries.term c 2 n‖ := by
  have hu := lseries_norm_eq_lem c K hc
  have hu' : Summable (fun n => ‖LSeries.term c (2 + t * I) n‖) := by
    simpa only [lseries_norm_eq_lem_2] using hu
  calc ‖LSeries c (2 + t * I)‖ = ‖∑' n, LSeries.term c (2 + t * I) n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term c (2 + t * I) n‖ := norm_tsum_le_tsum_norm hu'
    _ = ∑' n, ‖LSeries.term c 2 n‖ := by simp only [lseries_norm_eq_lem_2]

theorem lseries_integrable_eq_of_norm_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => LSeries c (2 + t * I) * integralDef_8 x (2 + t * I)) :=
  (integrable_measurable_eq_lem_2 x hx).bdd_mul (lseries_cont_eq_of_norm_lem c K hc).aestronglyMeasurable
    (Eventually.of_forall (lseries_norm_sum_le_lem c K hc))

private lemma convex_measure_eq_zero_lem_306 (x : ℝ) (hx : 2 ≤ x) (u : ℝ) (hu : x < u) : IsCoreArithmeticLePred88 x u = 0 := by
  unfold IsCoreArithmeticLePred88
  have h1 : ¬ u ≤ 1 := by linarith
  have h2 : ¬ u ≤ 2 := by linarith
  have h3 : ¬ u ≤ x := by linarith
  simp only [h1, h2, h3, if_false]

private lemma lseries_eq_of_norm_integral_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) (n : ℕ) :
    ∫ t : ℝ, LSeries.term c (2 + t * I) n * integralDef_8 x (2 + t * I) =
      2 * Real.pi * (c n * (IsCoreArithmeticLePred88 x n : ℂ)) := by
  have hc0 : c 0 = 0 := convex_measure_eq_zero_of_norm_lem_8 c K hc 0 (by norm_num)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  · simp_rw [LSeries.term_def₀ hc0, mul_assoc]
    rw [integral_const_mul]
    have h := convex_measure_eq_of_integral_lem_8 x hx (n : ℝ) (by exact_mod_cast Nat.pos_of_ne_zero hn)
    push_cast at h
    rw [h]
    ring

theorem lseries_sum_mem_of_norm_integral_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) :
    ∫ t : ℝ, LSeries c (2 + t * I) * integralDef_8 x (2 + t * I) =
      2 * Real.pi * ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hu := lseries_norm_eq_lem c K hc
  have hF_int : ∀ n : ℕ,
      Integrable (fun t : ℝ => LSeries.term c (2 + t * I) n * integralDef_8 x (2 + t * I)) := fun n =>
    (integrable_measurable_eq_lem_2 x hx).bdd_mul (lseries_cont_eq_lem c n).aestronglyMeasurable
      (Eventually.of_forall (fun t => (lseries_norm_eq_lem_2 c n t).le))
  have hF_sum : Summable (fun n : ℕ =>
      ∫ t : ℝ, ‖LSeries.term c (2 + t * I) n * integralDef_8 x (2 + t * I)‖) := by
    refine (hu.mul_right (∫ t : ℝ, ‖integralDef_8 x (2 + t * I)‖)).congr (fun n => ?_)
    simp_rw [norm_mul, lseries_norm_eq_lem_2]
    rw [integral_const_mul]
  have hsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hL : (fun t : ℝ => LSeries c (2 + t * I) * integralDef_8 x (2 + t * I)) =
      fun t : ℝ => ∑' n, LSeries.term c (2 + t * I) n * integralDef_8 x (2 + t * I) := by
    funext t
    exact (tsum_mul_right).symm
  rw [hL, ← hsum]
  simp_rw [lseries_eq_of_norm_integral_lem c K hc x hx]
  rw [tsum_mul_left]
  congr 1
  rw [tsum_eq_sum (s := Finset.Iic ⌊x⌋₊)]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    rcases le_or_gt n 1 with h1 | h1
    · rw [convex_measure_eq_zero_of_norm_lem_8 c K hc n h1, zero_mul, zero_mul]
    · have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (Finset.mem_Iic.mp hn)
      rw [convex_measure_le_lem_2006 x n h1 hnx]
      push_cast
      ring
  · intro n hn
    have hxn : x < n := (Nat.floor_lt hx0).mp (by simpa using hn)
    rw [convex_measure_eq_zero_lem_306 x hx n hxn]
    simp

end ConvexMeasureNs42
end Core
end Deduction
