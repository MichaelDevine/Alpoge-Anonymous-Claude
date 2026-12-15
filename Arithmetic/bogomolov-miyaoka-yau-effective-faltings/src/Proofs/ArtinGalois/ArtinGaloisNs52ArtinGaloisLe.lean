import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal Classical

theorem ArtinGaloisNs796.artin_galois_le_of_nat_deg_lem {a : ℝ} (ha : 0 ≤ a) (r : ℕ) : (a + 1) ^ (r + 1) ≤ a ^ (r + 1) + (r + 1) * (a + 1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := mul_le_mul_of_nonneg_right ih ha
    simp only [pow_succ] at *
    push_cast
    nlinarith [show 0 ≤ ((r : ℝ) + 1) * (a + 1) ^ r by positivity]

theorem artin_galois_eq_lem_7988 : IsMatrixLinearEqPred1526 := by
  intro core_arithmetic_ne_zero_lem_632 r
  refine ⟨4 * 2 ^ r + 2, by positivity, fun G _ C IsPolynomialRingsExistsPred180 l X w P hP N hN c hc he => ?_⟩
  have co := w.toComplexAnalyticNs
  obtain ⟨ω, h0, h1, h2⟩ := core_arithmetic_ne_zero_lem_632 G C IsPolynomialRingsExistsPred180 r l X w P hP N hN c hc he
  obtain ⟨a, ha⟩ := exists_nat_ge (max 1 (r * l P N / ω))
  rw [max_le_iff, div_le_iff₀ h0] at ha
  have ha0 : 0 < a := by exact_mod_cast ha.1
  have polynomial_rings_lt_lem_106 := ha.1
  obtain ⟨A, hA, k, hk, h3, h4⟩ := h1 (ω / (2 * a)) (by positivity)
  refine ⟨A, hA, k, hk, h3, ?_⟩
  have m1 := co.core_arithmetic_mem_lem_36 hA ha0
  have log_sum_prod_exists_lem := co.core_arithmetic_mem_lem_36 hP hk
  have abelian_heights_eq_lem_2914 := co.core_arithmetic_mem_lem_36 hN hk
  have h5 := h2 _ (co.mvpoly_poly_deriv_exists_lem_52 _ m1 _ log_sum_prod_exists_lem) _ abelian_heights_eq_lem_2914 ((a + 1) * k) (by positivity)
    (by convert co.abs_mem_lem_84 h3 a using 1; module)
  have core_arithmetic_eq_lem_23628 := w.lower _ m1 _ log_sum_prod_exists_lem
  have h7 := w.upper _ m1 _ log_sum_prod_exists_lem _ log_sum_prod_exists_lem _ abelian_heights_eq_lem_2914 a
    (by convert co.abs_mem_lem_84 (co.prop_fld_132 _ h3 _ (co.sub abelian_heights_eq_lem_2914)) a using 1; module) (by simpa using co.zero)
  rw [w.hom A hA A hA a a ha0 ha0, w.hom A hA P hP a k ha0 hk] at core_arithmetic_eq_lem_23628
  rw [w.hom A hA N hN a k ha0 hk, w.hom P hP N hN k k hk hk, ← pow_succ] at h7
  push_cast at h5
  rw [mul_pow] at h5
  have hK : (0 : ℝ) < k ^ (r + 1) := by positivity
  generalize (k : ℝ) ^ (r + 1) = K at *
  have h_dvd_hyp_98 : l (a • A + k • P) (k • N) - a ^ r * k * l A N ≤ (a + 1) ^ r * (ω * K) := by
    refine le_of_mul_le_mul_left (h7.trans ?_) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left (show r * l P N ≤ (a + 1) * ω by linarith)
      (show (0 : ℝ) ≤ (a + 1) ^ r * K by positivity)]
  have h_eq_hyp_32 : ((a : ℝ) + 1) ^ r ≤ 2 ^ r * a ^ r := by rw [← mul_pow]; gcongr; linarith
  have h_step_hyp_48100 := mul_le_mul_of_nonneg_right (ArtinGaloisNs796.artin_galois_le_of_nat_deg_lem a.cast_nonneg r) (mul_pos h0 hK).le
  have h_step_hyp_13094 : a * (ω * K) - ω * K / 2 ≤ a * l A A := by
    convert mul_le_mul_of_nonneg_left h4 a.cast_nonneg using 1
    field_simp
  have hW := mul_pos h0 hK
  rw [mul_left_comm] at h5
  generalize ω * K = W at *
  have h12 : W ≤ 2 * l A A := le_of_mul_le_mul_left (by nlinarith) (show (0 : ℝ) < a by positivity)
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hp : (0 : ℝ) < a ^ r := by positivity
  have h13 : k * (l A P - l A N) ≤ (2 * 2 ^ r + 1) * W := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (r + 1) * a ^ r by positivity)
    have e1 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 (show (0 : ℝ) ≤ r + 1 by positivity)
    have e2 := mul_le_mul_of_nonneg_left h_step_hyp_13094 hp.le
    have matrix_linear_eq_lem_9940 := mul_le_mul_of_nonneg_left h_eq_hyp_32 (show (0 : ℝ) ≤ (r + 1) * W by positivity)
    have matrix_linear_eq_lem_662 : 0 ≤ r * (a ^ r * W) := by positivity
    have matrix_linear_eq_lem_8308 := mul_pos hp hW
    rw [pow_succ (a : ℝ)] at h_step_hyp_48100
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h12 (show (0 : ℝ) ≤ 2 * 2 ^ r + 1 by positivity)]

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
