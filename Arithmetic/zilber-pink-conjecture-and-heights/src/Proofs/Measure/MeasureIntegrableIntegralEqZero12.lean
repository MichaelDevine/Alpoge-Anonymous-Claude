import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Measure.MeasureIntegralComplexEq13
import Proofs.Measure.MeasureComplexFilterEq2
import Proofs.Measure.MeasureIntegrableIntegralEqZero13

namespace AuxNs288
namespace Core
namespace AuxNs147

open Complex Filter Topology MeasureTheory

private lemma eq_zero_of_complex_norm_lem_10 (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (n : ℕ) (hn : n ≤ 1) :
    c n = 0 := by
  have h : ArithmeticFunction.vonMangoldt n = 0 := by
    interval_cases n
    · simp
    · exact ArithmeticFunction.vonMangoldt_apply_one
  have h' := hc n
  rw [h, mul_zero] at h'
  exact norm_le_zero_iff.mp h'

private lemma complex_norm_le_lem_155 (c : ℕ → ℂ) (K : ℝ)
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

private lemma norm_of_complex_lem_3 (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) :
    Summable (fun n => ‖LSeries.term c 2 n‖) := by
  have hΛ : Summable
      (fun n => ‖LSeries.term (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2 n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num))
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _)
    (complex_norm_le_lem_155 c K hc 2) (hΛ.mul_left _)

private lemma norm_eq_of_complex_lem_41 (c : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    ‖LSeries.term c (2 + t * I) n‖ = ‖LSeries.term c 2 n‖ := by
  simp [LSeries.norm_term_eq]

private lemma continuous_of_complex_lem_28 (c : ℕ → ℂ) (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term c (2 + t * I) n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    refine continuous_const.div
      (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn))) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    simp [hn]

private lemma continuous_of_complex_norm_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) :
    Continuous (fun t : ℝ => LSeries c (2 + t * I)) :=
  continuous_tsum (continuous_of_complex_lem_28 c) (norm_of_complex_lem_3 c K hc)
    (fun n t => (norm_eq_of_complex_lem_41 c n t).le)

private lemma norm_sum_le_of_complex_lem_16 (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (t : ℝ) :
    ‖LSeries c (2 + t * I)‖ ≤ ∑' n, ‖LSeries.term c 2 n‖ := by
  have hu := norm_of_complex_lem_3 c K hc
  have hu' : Summable (fun n => ‖LSeries.term c (2 + t * I) n‖) := by
    simpa only [norm_eq_of_complex_lem_41] using hu
  calc ‖LSeries c (2 + t * I)‖ = ‖∑' n, LSeries.term c (2 + t * I) n‖ := rfl
    _ ≤ ∑' n, ‖LSeries.term c (2 + t * I) n‖ := norm_tsum_le_tsum_norm hu'
    _ = ∑' n, ‖LSeries.term c 2 n‖ := by simp only [norm_eq_of_complex_lem_41]

theorem integrable_of_complex_norm_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) :
    Integrable (fun t : ℝ => LSeries c (2 + t * I) * integralComplexDef_3 x (2 + t * I)) :=
  (integrable_lem_20 x hx).bdd_mul (continuous_of_complex_norm_lem c K hc).aestronglyMeasurable
    (Eventually.of_forall (norm_sum_le_of_complex_lem_16 c K hc))

private lemma aux_eq_zero_lem_570 (x : ℝ) (hx : 2 ≤ x) (u : ℝ) (hu : x < u) : auxDef_2695 x u = 0 := by
  unfold auxDef_2695
  have h1 : ¬ u ≤ 1 := by linarith
  have h2 : ¬ u ≤ 2 := by linarith
  have h3 : ¬ u ≤ x := by linarith
  simp only [h1, h2, h3, if_false]

private lemma integral_complex_of_norm_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) (n : ℕ) :
    ∫ t : ℝ, LSeries.term c (2 + t * I) n * integralComplexDef_3 x (2 + t * I) =
      2 * Real.pi * (c n * (auxDef_2695 x n : ℂ)) := by
  have hc0 : c 0 = 0 := eq_zero_of_complex_norm_lem_10 c K hc 0 (by norm_num)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [hc0]
  · simp_rw [LSeries.term_def₀ hc0, mul_assoc]
    rw [integral_const_mul]
    have h := integral_complex_eq_lem_8 x hx (n : ℝ) (by exact_mod_cast Nat.pos_of_ne_zero hn)
    push_cast at h
    rw [h]
    ring

theorem integral_complex_mem_of_norm_lem (c : ℕ → ℂ) (K : ℝ)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ K * ArithmeticFunction.vonMangoldt n) (x : ℝ) (hx : 2 ≤ x) :
    ∫ t : ℝ, LSeries c (2 + t * I) * integralComplexDef_3 x (2 + t * I) =
      2 * Real.pi * ∑ n ∈ Finset.Iic ⌊x⌋₊, c n * ((x : ℂ) - n) := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hu := norm_of_complex_lem_3 c K hc
  have hF_int : ∀ n : ℕ,
      Integrable (fun t : ℝ => LSeries.term c (2 + t * I) n * integralComplexDef_3 x (2 + t * I)) := fun n =>
    (integrable_lem_20 x hx).bdd_mul (continuous_of_complex_lem_28 c n).aestronglyMeasurable
      (Eventually.of_forall (fun t => (norm_eq_of_complex_lem_41 c n t).le))
  have hF_sum : Summable (fun n : ℕ =>
      ∫ t : ℝ, ‖LSeries.term c (2 + t * I) n * integralComplexDef_3 x (2 + t * I)‖) := by
    refine (hu.mul_right (∫ t : ℝ, ‖integralComplexDef_3 x (2 + t * I)‖)).congr (fun n => ?_)
    simp_rw [norm_mul, norm_eq_of_complex_lem_41]
    rw [integral_const_mul]
  have hsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hL : (fun t : ℝ => LSeries c (2 + t * I) * integralComplexDef_3 x (2 + t * I)) =
      fun t : ℝ => ∑' n, LSeries.term c (2 + t * I) n * integralComplexDef_3 x (2 + t * I) := by
    funext t
    exact (tsum_mul_right).symm
  rw [hL, ← hsum]
  simp_rw [integral_complex_of_norm_lem c K hc x hx]
  rw [tsum_mul_left]
  congr 1
  rw [tsum_eq_sum (s := Finset.Iic ⌊x⌋₊)]
  · refine Finset.sum_congr rfl (fun n hn => ?_)
    rcases le_or_gt n 1 with h1 | h1
    · rw [eq_zero_of_complex_norm_lem_10 c K hc n h1, zero_mul, zero_mul]
    · have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx0).mp (Finset.mem_Iic.mp hn)
      rw [aux_eq_lem_7782 x n h1 hnx]
      push_cast
      ring
  · intro n hn
    have hxn : x < n := (Nat.floor_lt hx0).mp (by simpa using hn)
    rw [aux_eq_zero_lem_570 x hx n hxn]
    simp

end AuxNs147
end Core
end AuxNs288
