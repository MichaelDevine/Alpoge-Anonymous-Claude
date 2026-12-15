module
public import Proofs.AbelianHeights.CoreArithmeticNs2862Zmod362

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open Real

private lemma core_arithmetic_le_lem_2262 {p N T : ℕ} {l w : ℝ} (hl : 0 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (matrix_linear_eq_lem_8968 : (p : ℝ) ≤ exp (l / 100)) (h_lt_hyp_628 : N ≤ p ^ 4) :
    polynomialRingsDef_716 p N T l w ≤ 2 * exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
  have h_le_hyp_6776 : (p : ℝ) ^ 4 ≤ exp (4 * (l / 100)) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_nat_mul]; norm_num
  have hN : (N : ℝ) ≤ exp (4 * (l / 100)) :=
    le_trans (by exact_mod_cast h_lt_hyp_628) h_le_hyp_6776
  have h2 : (2 : ℝ) ^ T ≤ exp T := by
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = exp T := by rw [← Real.exp_nat_mul, mul_one]
  have h_eq_hyp_6708 : ((p : ℝ) / w) ^ 2 ≤ exp (4 * (l / 100)) := by
    calc ((p : ℝ) / w) ^ 2 = ((p : ℝ) * w⁻¹) ^ 2 := by rw [div_eq_mul_inv]
      _ ≤ (exp (l / 100) * exp (l / 100)) ^ 2 := by
          gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_add, ← Real.exp_nat_mul]; ring_nf
  have hX : (p : ℝ) ^ 4 * (N * 2 ^ T * exp l) *
      (((p : ℝ) / w) ^ 2 * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 ≤
      exp (4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
    calc _ ≤ exp (4 * (l / 100)) * (exp (4 * (l / 100)) * exp T * exp l) *
          (exp (4 * (l / 100)) * exp (150 * l * (l ^ 7) ^ 2)) ^ 2 := by gcongr
      _ = _ := by rw [sq]; simp only [← Real.exp_add]; ring_nf
  have h1 : 1 ≤ exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := Real.one_le_exp (by positivity)
  unfold polynomialRingsDef_716
  linarith

private lemma core_arithmetic_le_lem_2820 {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (matrix_linear_eq_lem_8968 : (p : ℝ) ≤ exp (l / 100)) (h_lt_hyp_628 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) :
    5 * polynomialRingsDef_716 p N T l w / exp (-(3 * l ^ 2 * T)) ≤ exp (4 * l ^ 2 * T) := by
  have hM := core_arithmetic_le_lem_2262 (T := T) (by linarith) hw hwl matrix_linear_eq_lem_8968 h_lt_hyp_628
  set Q := 4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)
    with h_step_hyp_55996
  have val_fld_1682 : 1 ≤ l := by linarith
  have hll : l ≤ l ^ 15 := le_self_pow₀ val_fld_1682 (by norm_num)
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ val_fld_1682) hT
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (10 : ℝ) ^ 16 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 16 = (10 ^ 8) ^ 2 := by norm_num
      _ ≤ l ^ 2 := by gcongr
  have hQ : 9 + Q + 3 * l ^ 2 * T ≤ 4 * l ^ 2 * T := by
    have h_step_hyp_4036 : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
    have h_norm_lt_hyp_22 : (10 : ℝ) ^ 16 * T ≤ l ^ 2 * T := by gcongr
    rw [h_step_hyp_55996, h_step_hyp_4036]
    linarith
  have h5 : 5 * polynomialRingsDef_716 p N T l w ≤ exp 9 * exp Q := by
    have h_step_hyp_48100 : (10 : ℝ) ≤ exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right h_step_hyp_48100 (exp_pos Q).le]
  rw [Real.exp_neg, div_inv_eq_mul]
  calc 5 * polynomialRingsDef_716 p N T l w * exp (3 * l ^ 2 * T) ≤ exp 9 * exp Q * exp (3 * l ^ 2 * T) :=
        mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ = exp (9 + Q + 3 * l ^ 2 * T) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp (4 * l ^ 2 * T) := Real.exp_le_exp.mpr hQ

private lemma core_arithmetic_le_lem_6780 {T : ℕ} {l : ℝ} (hl : 0 < l) :
    ((2 * (abelianHeightsDef_318 l T * (2 * T)) : ℕ) : ℝ) ≤ 4 * T * (2 * (T / l ^ 5) + 3) := by
  have hc : (⌈l ^ 2 * T / l ^ 7⌉₊ : ℝ) < T / l ^ 5 + 1 := by
    have h : l ^ 2 * T / l ^ 7 = T / l ^ 5 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [← h]
    exact Nat.ceil_lt_add_one (by positivity)
  have val_fld_2864 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  unfold abelianHeightsDef_318
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hc.le val_fld_2864]

theorem core_arithmetic_lt_lem_276 : IsExpLePred22 := by
  intro p N T l w _ hl hw hwl matrix_linear_eq_lem_8968 hT _ h_lt_hyp_628 h_le_hyp_10528
  have h_ne_zero_hyp_608 : 0 < l := by linarith
  have val_fld_1682 : 1 ≤ l := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ val_fld_1682) hT
  have val_fld_2864 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have val_fld_4070 : N ≠ 0 := by
    rintro rfl
    have h0 : (T : ℝ) ^ 2 ≤ 0 := by exact_mod_cast (show T ^ 2 ≤ 0 by simpa using h_le_hyp_10528)
    nlinarith
  have h_ne_zero_hyp_1368 : 0 ≤ 5 * polynomialRingsDef_716 p N T l w / exp (-(3 * l ^ 2 * T)) := by
    unfold polynomialRingsDef_716; positivity
  have hA := core_arithmetic_le_lem_2820 hl hw hwl matrix_linear_eq_lem_8968 h_lt_hyp_628 hT
  have hE := core_arithmetic_le_lem_6780 (T := T) h_ne_zero_hyp_608
  have hu : l ^ 2 * (T / l ^ 5) * 10 ^ 24 ≤ T := by
    have h3 : (10 : ℝ) ^ 24 ≤ l ^ 3 := by
      calc (10 : ℝ) ^ 24 = (10 ^ 8) ^ 3 := by norm_num
        _ ≤ l ^ 3 := by gcongr
    have h : l ^ 2 * (T / l ^ 5) = T / l ^ 3 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 val_fld_2864
  have h_mem_hyp_1354 : (10 : ℝ) ^ 104 * l ^ 2 ≤ T := by
    have h13 : (10 : ℝ) ^ 104 ≤ l ^ 13 := by
      calc (10 : ℝ) ^ 104 = (10 ^ 8) ^ 13 := by norm_num
        _ ≤ l ^ 13 := by gcongr
    calc (10 : ℝ) ^ 104 * l ^ 2 ≤ l ^ 13 * l ^ 2 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  have h_step_hyp_8386 : (T : ℝ) ^ 2 ≤ 10 ^ 13 * N := by exact_mod_cast h_le_hyp_10528
  have h_eq_hyp_322 : ((2 * (abelianHeightsDef_318 l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T) ≤ N * (T * log 2) := by
    have s1 := mul_le_mul_of_nonneg_right hE (by positivity : (0 : ℝ) ≤ 4 * l ^ 2 * T)
    have s2 : 4 * T * (2 * (T / l ^ 5) + 3) * (4 * l ^ 2 * T) =
        32 * T ^ 2 * (l ^ 2 * (T / l ^ 5)) + 48 * (l ^ 2 * T ^ 2) := by ring
    have witt_subspace_eq_lem_2272 := mul_le_mul_of_nonneg_left hu (sq_nonneg (T : ℝ))
    have witt_subspace_eq_lem_3180 := mul_le_mul_of_nonneg_right h_mem_hyp_1354 (sq_nonneg (T : ℝ))
    have witt_subspace_le_lem_560 := mul_le_mul_of_nonneg_right h_step_hyp_8386 val_fld_2864
    have core_arithmetic_eq_lem_5898 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (mul_nonneg (Nat.cast_nonneg N) val_fld_2864 : (0 : ℝ) ≤ N * T)
    have val_mem_lem_44 : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg N) val_fld_2864
    have h_eq_hyp_2210 : (0 : ℝ) ≤ T ^ 3 := pow_nonneg val_fld_2864 3
    nlinarith
  calc (5 * polynomialRingsDef_716 p N T l w / exp (-(3 * l ^ 2 * T))) ^ (2 * (abelianHeightsDef_318 l T * (2 * T)))
      ≤ exp (4 * l ^ 2 * T) ^ (2 * (abelianHeightsDef_318 l T * (2 * T))) := by gcongr
    _ = exp (((2 * (abelianHeightsDef_318 l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ exp (N * (T * log 2)) := Real.exp_le_exp.mpr h_eq_hyp_322
    _ = (exp (log 2) ^ T) ^ N := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ = ((2 : ℝ) ^ T) ^ N := by rw [Real.exp_log two_pos]
    _ < (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
        push_cast
        exact pow_lt_pow_left₀ (by linarith) (by positivity) val_fld_4070

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
