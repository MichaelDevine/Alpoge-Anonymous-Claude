module
public import Proofs.Weierstrass.WeierstrassMatrixZmod

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open Real

private lemma exp_le_lem_109 {p N T : ℕ} {l w : ℝ} (hl : 0 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (aux_sym_7039 : (p : ℝ) ≤ exp (l / 100)) (h_step_16365 : N ≤ p ^ 4) :
    auxDef_8000 p N T l w ≤ 2 * exp (4 * (l / 100) + (4 * (l / 100) + T + l) +
      2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)) := by
  have h_step_24319 : (p : ℝ) ^ 4 ≤ exp (4 * (l / 100)) := by
    calc (p : ℝ) ^ 4 ≤ exp (l / 100) ^ 4 := by gcongr
      _ = exp (4 * (l / 100)) := by rw [← Real.exp_nat_mul]; norm_num
  have hN : (N : ℝ) ≤ exp (4 * (l / 100)) :=
    le_trans (by exact_mod_cast h_step_16365) h_step_24319
  have h2 : (2 : ℝ) ^ T ≤ exp T := by
    calc (2 : ℝ) ^ T ≤ exp 1 ^ T := by
          gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = exp T := by rw [← Real.exp_nat_mul, mul_one]
  have h_step_38512 : ((p : ℝ) / w) ^ 2 ≤ exp (4 * (l / 100)) := by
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
  unfold auxDef_8000
  linarith

private lemma exp_le_lem_141 {p N T : ℕ} {l w : ℝ} (hl : 10 ^ 8 ≤ l) (hw : 0 < w)
    (hwl : w⁻¹ ≤ exp (l / 100)) (aux_sym_7039 : (p : ℝ) ≤ exp (l / 100)) (h_step_16365 : N ≤ p ^ 4)
    (hT : l ^ 15 ≤ T) :
    5 * auxDef_8000 p N T l w / exp (-(3 * l ^ 2 * T)) ≤ exp (4 * l ^ 2 * T) := by
  have hM := exp_le_lem_109 (T := T) (by linarith) hw hwl aux_sym_7039 h_step_16365
  set Q := 4 * (l / 100) + (4 * (l / 100) + T + l) + 2 * (4 * (l / 100) + 150 * l * (l ^ 7) ^ 2)
    with h_step_49587
  have aux_sym_2961 : 1 ≤ l := by linarith
  have hll : l ≤ l ^ 15 := le_self_pow₀ aux_sym_2961 (by norm_num)
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ aux_sym_2961) hT
  have aux_sym_7560 : (10 : ℝ) ^ 16 ≤ l ^ 2 := by
    calc (10 : ℝ) ^ 16 = (10 ^ 8) ^ 2 := by norm_num
      _ ≤ l ^ 2 := by gcongr
  have hQ : 9 + Q + 3 * l ^ 2 * T ≤ 4 * l ^ 2 * T := by
    have h_step_3555 : 150 * l * (l ^ 7) ^ 2 = 150 * l ^ 15 := by ring
    have h_step_17156 : (10 : ℝ) ^ 16 * T ≤ l ^ 2 * T := by gcongr
    rw [h_step_49587, h_step_3555]
    linarith
  have h5 : 5 * auxDef_8000 p N T l w ≤ exp 9 * exp Q := by
    have h_step_42554 : (10 : ℝ) ≤ exp 9 := by linarith [Real.add_one_le_exp (9 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_right h_step_42554 (exp_pos Q).le]
  rw [Real.exp_neg, div_inv_eq_mul]
  calc 5 * auxDef_8000 p N T l w * exp (3 * l ^ 2 * T) ≤ exp 9 * exp Q * exp (3 * l ^ 2 * T) :=
        mul_le_mul_of_nonneg_right h5 (exp_pos _).le
    _ = exp (9 + Q + 3 * l ^ 2 * T) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp (4 * l ^ 2 * T) := Real.exp_le_exp.mpr hQ

private lemma aux_lem_33159 {T : ℕ} {l : ℝ} (hl : 0 < l) :
    ((2 * (auxDef_4828 l T * (2 * T)) : ℕ) : ℝ) ≤ 4 * T * (2 * (T / l ^ 5) + 3) := by
  have hc : (⌈l ^ 2 * T / l ^ 7⌉₊ : ℝ) < T / l ^ 5 + 1 := by
    have h : l ^ 2 * T / l ^ 7 = T / l ^ 5 := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [← h]
    exact Nat.ceil_lt_add_one (by positivity)
  have aux_sym_4786 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  unfold auxDef_4828
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hc.le aux_sym_4786]

theorem aux_lem_11109 : expDef_73 := by
  intro p N T l w _ hl hw hwl aux_sym_7039 hT _ h_step_16365 h_step_37502
  have h_step_17229 : 0 < l := by linarith
  have aux_sym_2961 : 1 ≤ l := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ aux_sym_2961) hT
  have aux_sym_4786 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have aux_sym_6804 : N ≠ 0 := by
    rintro rfl
    have h0 : (T : ℝ) ^ 2 ≤ 0 := by exact_mod_cast (show T ^ 2 ≤ 0 by simpa using h_step_37502)
    nlinarith
  have h_step_37854 : 0 ≤ 5 * auxDef_8000 p N T l w / exp (-(3 * l ^ 2 * T)) := by
    unfold auxDef_8000; positivity
  have hA := exp_le_lem_141 hl hw hwl aux_sym_7039 h_step_16365 hT
  have hE := aux_lem_33159 (T := T) h_step_17229
  have hu : l ^ 2 * (T / l ^ 5) * 10 ^ 24 ≤ T := by
    have h3 : (10 : ℝ) ^ 24 ≤ l ^ 3 := by
      calc (10 : ℝ) ^ 24 = (10 ^ 8) ^ 3 := by norm_num
        _ ≤ l ^ 3 := by gcongr
    have h : l ^ 2 * (T / l ^ 5) = T / l ^ 3 := by
      rw [mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h3 aux_sym_4786
  have h_step_16490 : (10 : ℝ) ^ 104 * l ^ 2 ≤ T := by
    have h13 : (10 : ℝ) ^ 104 ≤ l ^ 13 := by
      calc (10 : ℝ) ^ 104 = (10 ^ 8) ^ 13 := by norm_num
        _ ≤ l ^ 13 := by gcongr
    calc (10 : ℝ) ^ 104 * l ^ 2 ≤ l ^ 13 * l ^ 2 := by gcongr
      _ = l ^ 15 := by ring
      _ ≤ T := hT
  have h_step_7376 : (T : ℝ) ^ 2 ≤ 10 ^ 13 * N := by exact_mod_cast h_step_37502
  have h_step_2030 : ((2 * (auxDef_4828 l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T) ≤ N * (T * log 2) := by
    have s1 := mul_le_mul_of_nonneg_right hE (by positivity : (0 : ℝ) ≤ 4 * l ^ 2 * T)
    have s2 : 4 * T * (2 * (T / l ^ 5) + 3) * (4 * l ^ 2 * T) =
        32 * T ^ 2 * (l ^ 2 * (T / l ^ 5)) + 48 * (l ^ 2 * T ^ 2) := by ring
    have aux_sym_7098 := mul_le_mul_of_nonneg_left hu (sq_nonneg (T : ℝ))
    have aux_sym_9858 := mul_le_mul_of_nonneg_right h_step_16490 (sq_nonneg (T : ℝ))
    have aux_sym_4813 := mul_le_mul_of_nonneg_right h_step_7376 aux_sym_4786
    have aux_sym_2697 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (mul_nonneg (Nat.cast_nonneg N) aux_sym_4786 : (0 : ℝ) ≤ N * T)
    have aux_sym_6329 : (0 : ℝ) ≤ N * T := mul_nonneg (Nat.cast_nonneg N) aux_sym_4786
    have h_step_12797 : (0 : ℝ) ≤ T ^ 3 := pow_nonneg aux_sym_4786 3
    nlinarith
  calc (5 * auxDef_8000 p N T l w / exp (-(3 * l ^ 2 * T))) ^ (2 * (auxDef_4828 l T * (2 * T)))
      ≤ exp (4 * l ^ 2 * T) ^ (2 * (auxDef_4828 l T * (2 * T))) := by gcongr
    _ = exp (((2 * (auxDef_4828 l T * (2 * T)) : ℕ) : ℝ) * (4 * l ^ 2 * T)) := by
        rw [← Real.exp_nat_mul]
    _ ≤ exp (N * (T * log 2)) := Real.exp_le_exp.mpr h_step_2030
    _ = (exp (log 2) ^ T) ^ N := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ = ((2 : ℝ) ^ T) ^ N := by rw [Real.exp_log two_pos]
    _ < (((2 ^ T : ℕ) : ℝ) + 1) ^ N := by
        push_cast
        exact pow_lt_pow_left₀ (by linarith) (by positivity) aux_sym_6804

end AuxNs3019.AuxNs6114.AuxNs4897
