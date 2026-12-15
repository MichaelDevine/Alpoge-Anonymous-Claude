import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionSum418
import Proofs.CoreArithmetic.DeductionPolynomialRings944
import Proofs.CoreArithmetic.DeductionCoreArithmeticLePart2
import Proofs.ZetaLSeries.DeductionSumMem2176
import Proofs.ConvexMeasure.DeductionContLogLt
import Proofs.ConvexMeasure.DeductionIntegrableLogSum
import Proofs.ConvexMeasure.DeductionLogIntegralEq

namespace Deduction
namespace ConvexMeasureNs364

open Complex

private noncomputable def IsContIntegrableLogLePred (l n t : ℝ) : ℝ :=
  √t * (l * (4 / 25 * Real.log t + 5 / 2) +
        n * (Real.log t ^ 2 / 25 + 3 / 10 * Real.log t + 13 / 2) + 6) +
      (l + n + 1) * (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) +
      n * (7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t)

private lemma integrable_prop_of_cont_lem_4 (f : ℝ → ℝ) (c y : ℝ) (h_mem_hyp_4048 : c ≤ y)
    (hf : ∀ t, c ≤ t → t ≤ y → ContinuousAt f t) :
    IntervalIntegrable f MeasureTheory.volume c y := by
  apply ContinuousOn.intervalIntegrable
  intro t ht
  rw [Set.uIcc_of_le h_mem_hyp_4048] at ht
  exact (hf t ht.1 ht.2).continuousWithinAt

private lemma log_sum_le_of_prime_lem_24 (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (abelian_heights_eq_lem_1782 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k) (t : ℝ) (ht : 1 ≤ t) :
    0 ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, b k - ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ∧
      ∑ k ∈ Finset.Iic ⌊t⌋₊, b k - ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ≤
        n * (7 / 5 * √t + 2 * t ^ (1 / 3 : ℝ) * Real.log t) := by
  rw [← Finset.sum_sub_distrib]
  refine ⟨Finset.sum_nonneg fun k _ => (hb k).1, ?_⟩
  have h1 := log_prime_sum_le_lem_20 t ht
  rw [← Finset.sum_sub_distrib] at h1
  calc ∑ k ∈ Finset.Iic ⌊t⌋₊, (b k - a k * Real.log k)
      ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, n * (ArithmeticFunction.vonMangoldt k -
          if k.Prime then Real.log k else 0) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k.Prime
        · simp only [hk, ite_true, ArithmeticFunction.vonMangoldt_apply_prime hk, abelian_heights_eq_lem_1782 k hk]; simp
        · simp only [hk, ite_false, sub_zero]; exact (hb k).2
    _ = n * ∑ k ∈ Finset.Iic ⌊t⌋₊, (ArithmeticFunction.vonMangoldt k -
          if k.Prime then Real.log k else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)

private lemma log_abs_le_of_prime_lem (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (abelian_heights_eq_lem_1782 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ logDef_72 l n 1 t + 2 * l * Real.log t)
    (t : ℝ) (ht : 16 ≤ t) :
    |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ IsContIntegrableLogLePred l n t := by
  obtain ⟨h0, h1⟩ := log_sum_le_of_prime_lem_24 a b n hn hb abelian_heights_eq_lem_1782 t (by linarith)
  have h2 := hψ t ht
  have h3 := log_le_lem_1430 l n 1 t hl (by linarith) zero_le_one ht
  rw [abs_le] at h2 ⊢
  unfold IsContIntegrableLogLePred
  constructor <;> nlinarith

private lemma log_abs_sum_le_lem_2 (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (h_step_hyp_60220 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (t : ℝ) (ht : 1 ≤ t) :
    |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ 3 * n * t := by
  have h0 : 0 ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (ha k) (Real.log_natCast_nonneg k)
  have h1 : ∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k ≤ ∑ k ∈ Finset.Iic ⌊t⌋₊, b k :=
    Finset.sum_le_sum fun k _ => by linarith [(hb k).1]
  have h2 : ∑ k ∈ Finset.Iic ⌊t⌋₊, b k ≤
      n * ∑ k ∈ Finset.Iic ⌊t⌋₊, ArithmeticFunction.vonMangoldt k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => h_step_hyp_60220 k
  have h3 := sum_le_lem_930 t ht
  have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ n by linarith)
  rw [abs_le]; constructor <;> nlinarith

private lemma convex_measure_eq_lem_7568 (l n t s L r : ℝ) (hs : 0 < s) (hst : s * s = t) (hL : 0 < L) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * (t * r) * L)) /
        (t * L ^ 2) =
      n / 25 * (1 / s) + (4 / 25 * l + 3 / 10 * n) * (1 / (s * L)) +
        (5 / 2 * l + 13 / 2 * n + 6 + 7 / 5 * n) * (1 / (s * L ^ 2)) + 2 * n * (r / L) +
        (l + n + 1) * ((L ^ 2 / 50 + 16 / 5 * L + 20) / (t * L ^ 2)) := by
  subst hst
  field_simp
  ring

private lemma log_abs_sum_le_lem_8 (a b : ℕ → ℝ) (n : ℝ) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (h_step_hyp_60220 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k) (t : ℝ) (ht : 2 ≤ t) :
    |(∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| ≤
      3 * n * (1 / Real.log t ^ 2) := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hden : 0 < t * Real.log t ^ 2 := by positivity
  have hft : (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t) / (t * Real.log t ^ 2) =
      (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2 := by
    rw [sub_div, div_mul_cancel_left₀ matrix_linear_exists_lem_1318.ne', one_div]
  rw [← hft, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| ≤ 3 * n * t :=
        log_abs_sum_le_lem_2 a b n hn ha hb h_step_hyp_60220 t (by linarith)
    _ = 3 * n * (1 / Real.log t ^ 2) * (t * Real.log t ^ 2) := by field_simp

private lemma log_abs_le_of_prime_lem_10 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (abelian_heights_eq_lem_1782 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ logDef_72 l n 1 t + 2 * l * Real.log t)
    (t : ℝ) (ht : 16 ≤ t) :
    |(∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2| ≤
      n / 25 * (1 / √t) + (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
        (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
        2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
        (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2)) := by
  have matrix_linear_exists_lem_1318 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos (by linarith)
  have hden : 0 < t * Real.log t ^ 2 := by positivity
  have hs : 0 < √t := Real.sqrt_pos.mpr matrix_linear_exists_lem_1318
  have hsq : √t * √t = t := Real.mul_self_sqrt matrix_linear_exists_lem_1318.le
  have hr : t ^ (1 / 3 : ℝ) = t * t ^ (-(2 / 3) : ℝ) := by
    rw [show (1 / 3 : ℝ) = 1 + (-(2 / 3)) by norm_num, Real.rpow_add matrix_linear_exists_lem_1318, Real.rpow_one]
  have hft : (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t) / (t * Real.log t ^ 2) =
      (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) - 1 / Real.log t ^ 2 := by
    rw [sub_div, div_mul_cancel_left₀ matrix_linear_exists_lem_1318.ne', one_div]
  have hX : 0 ≤ 1 / (√t * Real.log t ^ 2) := by positivity
  have h_le_hyp_11888 := mul_nonneg (show 0 ≤ n by linarith) hX
  rw [← hft, abs_div, abs_of_pos hden]
  calc |∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k - t| / (t * Real.log t ^ 2)
      ≤ IsContIntegrableLogLePred l n t / (t * Real.log t ^ 2) :=
        div_le_div_of_nonneg_right (log_abs_le_of_prime_lem a b l n hl hn hb abelian_heights_eq_lem_1782 hψ t ht) hden.le
    _ = n / 25 * (1 / √t) + (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
        (5 / 2 * l + 13 / 2 * n + 6 + 7 / 5 * n) * (1 / (√t * Real.log t ^ 2)) +
        2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
        (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) / (t * Real.log t ^ 2)) := by
      unfold IsContIntegrableLogLePred
      rw [hr]
      exact convex_measure_eq_lem_7568 l n t (√t) (Real.log t) (t ^ (-(2 / 3) : ℝ)) hs hsq hL
    _ ≤ _ := by nlinarith

theorem convex_measure_prop_of_log_prime_lem_10 (a b : ℕ → ℝ) (l n : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (ha : ∀ k : ℕ, 0 ≤ a k) (ha0 : a 0 = 0) (polynomial_rings_lt_lem_106 : a 1 = 0)
    (hb : ∀ k : ℕ, 0 ≤ b k - a k * Real.log k ∧
      b k - a k * Real.log k ≤ n * ArithmeticFunction.vonMangoldt k)
    (abelian_heights_eq_lem_1782 : ∀ k : ℕ, k.Prime → b k = a k * Real.log k)
    (h_step_hyp_60220 : ∀ k : ℕ, b k ≤ n * ArithmeticFunction.vonMangoldt k)
    (hψ : ∀ t : ℝ, 16 ≤ t →
      |∑ k ∈ Finset.Iic ⌊t⌋₊, b k - t| ≤ logDef_72 l n 1 t + 2 * l * Real.log t) (x : ℝ) (hx : 16 ≤ x) :
    |∑ k ∈ Finset.Iic ⌊x⌋₊, a k - MatrixLinearNs1928 x| ≤ polynomialRingsDef_944 l n x := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have core_arithmetic_le_lem_1142 : 0 ≤ n := by linarith
  have h_le_hyp_5122 : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨hint, hsum⟩ := Core.ConvexMeasureNs1498.integrable_log_sum_mem_lem a ha0 polynomial_rings_lt_lem_106 x hx2
  have h_eq_hyp_4546 := Core.ConvexMeasureNs1498.log_integral_eq_lem_6 x hx2
  have hinv : ∀ y : ℝ, 2 ≤ y →
      IntervalIntegrable (fun t : ℝ => 1 / Real.log t ^ 2) MeasureTheory.volume 2 y := by
    intro y hy
    apply integrable_prop_of_cont_lem_4 _ 2 y hy
    intro t ht _
    have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    fun_prop (disch := first | assumption | exact pow_ne_zero _ hL | (intro h; linarith))
  have hf : IntervalIntegrable (fun t : ℝ => (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) /
      (t * Real.log t ^ 2) - 1 / Real.log t ^ 2) MeasureTheory.volume 2 x := hint.sub (hinv x hx2)
  have coreArithmeticDef_2274 : ∑ k ∈ Finset.Iic ⌊x⌋₊, a k - MatrixLinearNs1928 x =
      (∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x +
        (∫ t in (2 : ℝ)..x, ((∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) -
          1 / Real.log t ^ 2)) + 2 / Real.log 2 := by
    rw [hsum, h_eq_hyp_4546, intervalIntegral.integral_sub hint (hinv x hx2)]; ring
  rw [coreArithmeticDef_2274]
  set F : ℝ → ℝ := fun t => (∑ k ∈ Finset.Iic ⌊t⌋₊, a k * Real.log k) / (t * Real.log t ^ 2) -
    1 / Real.log t ^ 2 with h_step_hyp_33128
  have hA : |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x| ≤
      IsContIntegrableLogLePred l n x / Real.log x := by
    rw [abs_div, abs_of_pos h_le_hyp_5122]
    exact div_le_div_of_nonneg_right (log_abs_le_of_prime_lem a b l n hl hn hb abelian_heights_eq_lem_1782 hψ x hx) h_le_hyp_5122.le
  have hc : |2 / Real.log 2| ≤ 3 := by
    have h2 := Real.log_two_gt_d9
    have h2p : 0 < Real.log 2 := by linarith
    rw [abs_of_pos (by positivity), div_le_iff₀ h2p]
    linarith
  have h_subset_hyp_82 : Set.uIcc (2 : ℝ) 16 ⊆ Set.uIcc 2 x := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le hx2]
    exact Set.Icc_subset_Icc le_rfl hx
  have h_step_hyp_51202 : Set.uIcc (16 : ℝ) x ⊆ Set.uIcc 2 x := by
    rw [Set.uIcc_of_le hx, Set.uIcc_of_le hx2]
    exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have h1 : IntervalIntegrable (fun t => |F t|) MeasureTheory.volume 2 16 := hf.abs.mono_set h_subset_hyp_82
  have h2 : IntervalIntegrable (fun t => |F t|) MeasureTheory.volume 16 x := hf.abs.mono_set h_step_hyp_51202
  have hI1 : ∫ t in (2 : ℝ)..16, |F t| ≤ 33 * n := by
    calc ∫ t in (2 : ℝ)..16, |F t| ≤ ∫ t in (2 : ℝ)..16, 3 * n * (1 / Real.log t ^ 2) := by
          apply intervalIntegral.integral_mono_on (by norm_num) h1 ((hinv 16 (by norm_num)).const_mul _)
          intro t ht
          exact log_abs_sum_le_lem_8 a b n hn ha hb h_step_hyp_60220 t ht.1
      _ = 3 * n * ∫ t in (2 : ℝ)..16, 1 / Real.log t ^ 2 := intervalIntegral.integral_const_mul _ _
      _ ≤ 3 * n * 11 :=
          mul_le_mul_of_nonneg_left log_integral_le_lem_18 (by positivity)
      _ = 33 * n := by ring
  have hI2 : ∫ t in (16 : ℝ)..x, |F t| ≤
      n / 25 * (2 * √x) +
        (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
        (5 / 2 * l + 8 * n + 6) *
          (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
        2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) +
        (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
          20 / Real.log 16) := by
    have hS : ∫ t in (16 : ℝ)..x, (n / 25 * (1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
          2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2))) =
        n / 25 * (∫ t in (16 : ℝ)..x, 1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (∫ t in (16 : ℝ)..x, 1 / (√t * Real.log t ^ 2)) +
          2 * n * (∫ t in (16 : ℝ)..x, t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * (∫ t in (16 : ℝ)..x, (Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2)) := by
      rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_add, intervalIntegral.integral_add]
      · simp only [intervalIntegral.integral_const_mul]
      all_goals
        apply integrable_prop_of_cont_lem_4 _ 16 x hx
        intro t ht _
        have matrix_linear_exists_lem_1318 : t ≠ 0 := by intro h; linarith
        have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        have hL2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ hL
        have hsL : √t * Real.log t ≠ 0 := mul_ne_zero hs hL
        have h_eq_hyp_6394 : √t * Real.log t ^ 2 ≠ 0 := mul_ne_zero hs hL2
        have h_log_ne_zero_hyp_2 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero matrix_linear_exists_lem_1318 hL2
        fun_prop (disch := first | assumption | exact Or.inl matrix_linear_exists_lem_1318)
    have h_mem_hyp_42 : IntervalIntegrable (fun t : ℝ => n / 25 * (1 / √t) +
          (4 / 25 * l + 3 / 10 * n) * (1 / (√t * Real.log t)) +
          (5 / 2 * l + 8 * n + 6) * (1 / (√t * Real.log t ^ 2)) +
          2 * n * (t ^ (-(2 / 3) : ℝ) / Real.log t) +
          (l + n + 1) * ((Real.log t ^ 2 / 50 + 16 / 5 * Real.log t + 20) /
            (t * Real.log t ^ 2))) MeasureTheory.volume 16 x := by
      apply integrable_prop_of_cont_lem_4 _ 16 x hx
      intro t ht _
      have matrix_linear_exists_lem_1318 : t ≠ 0 := by intro h; linarith
      have hL : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
      have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have hL2 : Real.log t ^ 2 ≠ 0 := pow_ne_zero _ hL
      have hsL : √t * Real.log t ≠ 0 := mul_ne_zero hs hL
      have h_eq_hyp_6394 : √t * Real.log t ^ 2 ≠ 0 := mul_ne_zero hs hL2
      have h_log_ne_zero_hyp_2 : t * Real.log t ^ 2 ≠ 0 := mul_ne_zero matrix_linear_exists_lem_1318 hL2
      fun_prop (disch := first | assumption | exact Or.inl matrix_linear_exists_lem_1318)
    have hmono := intervalIntegral.integral_mono_on hx h2 h_mem_hyp_42
      (fun t ht => log_abs_le_of_prime_lem_10 a b l n hl hn hb abelian_heights_eq_lem_1782 hψ t ht.1)
    rw [hS] at hmono
    have mvpoly_poly_eq_lem_1986 : ∫ t in (16 : ℝ)..x, 1 / √t ≤ 2 * √x := by
      have h := Core.ConvexMeasureNs1498.has_deriv_deriv_integral_le_lem x hx2
      have ia : IntervalIntegrable (fun t : ℝ => 1 / √t) MeasureTheory.volume 2 16 := by
        apply integrable_prop_of_cont_lem_4 _ 2 16 (by norm_num)
        intro t ht _
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        fun_prop (disch := assumption)
      have ib : IntervalIntegrable (fun t : ℝ => 1 / √t) MeasureTheory.volume 16 x := by
        apply integrable_prop_of_cont_lem_4 _ 16 x hx
        intro t ht _
        have hs : √t ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
        fun_prop (disch := assumption)
      have hnn : 0 ≤ ∫ t in (2 : ℝ)..16, 1 / √t :=
        intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by positivity)
      rw [← intervalIntegral.integral_add_adjacent_intervals ia ib] at h
      linarith
    have polynomial_rings_eq_lem_4406 := log_integral_le_lem_2 x hx
    have polynomial_rings_eq_lem_3516 := log_integral_le_lem_12 x hx
    have polynomial_rings_exists_lem_690 := log_integral_le_lem_20 x hx
    have core_arithmetic_le_lem_4402 := log_integral_le_lem_10 x hx
    have c1 := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 (show 0 ≤ n / 25 by linarith)
    have c2 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (show 0 ≤ 4 / 25 * l + 3 / 10 * n by linarith)
    have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_3516 (show 0 ≤ 5 / 2 * l + 8 * n + 6 by linarith)
    have combinatoricsGraphDef_634 := mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_690 (show 0 ≤ 2 * n by linarith)
    have combinatoricsGraphDef_290 := mul_le_mul_of_nonneg_left core_arithmetic_le_lem_4402 (show 0 ≤ l + n + 1 by linarith)
    linarith
  have hI : |∫ t in (2 : ℝ)..x, F t| ≤ 33 * n + (n / 25 * (2 * √x) +
        (4 / 25 * l + 3 / 10 * n) * (4 * √x / Real.log x + 2 * x ^ (1 / 4 : ℝ) / Real.log 16) +
        (5 / 2 * l + 8 * n + 6) *
          (8 * √x / Real.log x ^ 2 + 2 * x ^ (1 / 4 : ℝ) / Real.log 16 ^ 2) +
        2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) +
        (l + n + 1) * (Real.log (x / 16) / 50 + 16 / 5 * Real.log (Real.log x / Real.log 16) +
          20 / Real.log 16)) := by
    calc |∫ t in (2 : ℝ)..x, F t| ≤ ∫ t in (2 : ℝ)..x, |F t| :=
          intervalIntegral.abs_integral_le_integral_abs hx2
      _ = (∫ t in (2 : ℝ)..16, |F t|) + ∫ t in (16 : ℝ)..x, |F t| :=
          (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
      _ ≤ _ := add_le_add hI1 hI2
  have h_log_hyp_256 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have core_arithmetic_eq_lem_23628 : 2 * n * (3 / Real.log 16 * x ^ (1 / 3 : ℝ)) ≤ 11 / 5 * n * x ^ (1 / 3 : ℝ) := by
    have h2 := Real.log_two_gt_d9
    have h_norm_lt_hyp_22 : 0 < Real.log 16 := by rw [h_log_hyp_256]; linarith
    have hq : 3 / Real.log 16 ≤ 11 / 10 := by
      rw [div_le_iff₀ h_norm_lt_hyp_22, h_log_hyp_256]; linarith
    have hxq : 0 ≤ n * x ^ (1 / 3 : ℝ) := mul_nonneg core_arithmetic_le_lem_1142 (by positivity)
    nlinarith
  have h_eq_hyp_6180 : |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x +
      (∫ t in (2 : ℝ)..x, F t) + 2 / Real.log 2| ≤
      |(∑ k ∈ Finset.Iic ⌊x⌋₊, a k * Real.log k - x) / Real.log x| +
        |∫ t in (2 : ℝ)..x, F t| + |2 / Real.log 2| :=
    (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
  unfold polynomialRingsDef_944
  unfold IsContIntegrableLogLePred at hA
  linarith

end ConvexMeasureNs364
end Deduction
