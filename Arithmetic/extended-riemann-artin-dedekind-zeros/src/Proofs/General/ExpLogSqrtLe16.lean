module

public import Proofs.General.SqrtLe6

@[expose] public section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434.AuxNs887

theorem exp_log_le_of_sqrt_lem {k : ℕ} (hk : 1 ≤ k) {c aux_sym_1629 : ℕ} {C R₀ t s Θ M a H T : ℝ} (ht : 0 < t) (aux_sym_1270 : t = s ^ 2)
    (hs1 : 1 ≤ s) (aux_sym_1427 : (k : ℝ) ≤ s) (h_step_16016 : 100 ≤ Θ) (hM1 : 1 ≤ M) (h_step_32698 : C ≤ Θ ^ aux_sym_1629)
    (h_step_7291 : 10 ^ 8 * Θ ^ (aux_sym_1629 + 3) ≤ Θ ^ c) (h_step_24297 : 10 ^ 8 * Θ ^ (aux_sym_1629 + 5) ≤ Θ ^ c) (h_step_33949 : (k : ℝ) ≤ T)
    (h_step_8625 : Real.log T ≤ Θ) (hρ : R₀ ≤ 207 * Θ ^ 2 * Real.sqrt M * t) (hR1 : 1 ≤ R₀) (aux_sym_4153 : 1 ≤ a)
    (aux_sym_2090 : a ≤ 2) (h_step_6656 : 1 ≤ H) (h_step_12701 : Real.log (2 * H) ≤ 2 * Θ)
    (h_step_34656 : k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) ≤ t) :
    C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤ k * t * (M * Θ ^ c * t) / 4 ∧
      C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤ k * t * (M * Θ ^ c * t) / 4 := by
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) < Θ := by linarith
  have aux_sym_7333 : (0 : ℝ) ≤ M := by linarith
  have h_step_35554 := Real.sqrt_nonneg M
  have h_step_24407 : Real.sqrt M * Real.sqrt M = M := Real.mul_self_sqrt aux_sym_7333
  have h_step_7801 : Real.sqrt M ≤ M := sqrt_le_lem_75 hM1
  have h_step_29135 : 0 ≤ Θ ^ aux_sym_1629 := pow_nonneg h_step_23845.le _
  have h_step_1293 : 0 ≤ (k : ℝ) * M * t ^ 2 := by positivity
  have h_step_22640 : 0 ≤ 207 * Θ ^ 2 * Real.sqrt M * t := by positivity
  have aux_sym_3783 : (k : ℝ) * t * (M * Θ ^ c * t) / 4 = Θ ^ c * (k * M * t ^ 2) / 4 := by ring
  constructor
  · have h_step_3503 : 0 ≤ Real.log (Real.exp 1 * k) := by
      apply Real.log_nonneg
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith
    have hlk : Real.log (Real.exp 1 * k) ≤ 2 * Θ := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt (by linarith)), Real.log_exp]
      have := Real.log_le_log (by linarith) h_step_33949
      linarith
    have hy0 : 0 ≤ (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) h_step_3503
    have hy : (k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) ≤
        k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ) := by
      have aux_sym_7635 : (2 * R₀) ^ 2 ≤ (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have aux_sym_4725 := mul_le_mul aux_sym_7635 hlk h_step_3503 (sq_nonneg _)
      have aux_sym_5959 := mul_le_mul_of_nonneg_left aux_sym_4725 (Nat.cast_nonneg (α := ℝ) k)
      linarith
    have hC := mul_le_mul h_step_32698 hy hy0 h_step_29135
    have aux_sym_7699 : Θ ^ aux_sym_1629 * ((k : ℝ) * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) ^ 2 * (2 * Θ)) =
        342792 * Θ ^ (aux_sym_1629 + 5) * (k * M * t ^ 2) := by
      calc _ = 342792 * (Θ ^ aux_sym_1629 * Θ ^ 5) * (k * (Real.sqrt M * Real.sqrt M) * t ^ 2) := by ring
        _ = _ := by rw [h_step_24407, ← pow_add]
    have h_step_53896 := mul_le_mul_of_nonneg_right h_step_24297 h_step_1293
    have h_step_42187 := mul_nonneg (pow_nonneg h_step_23845.le (aux_sym_1629 + 5)) h_step_1293
    have aux_sym_2158 : C * k * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k) =
        C * ((k : ℝ) * (2 * R₀) ^ 2 * Real.log (Real.exp 1 * k)) := by ring
    rw [aux_sym_2158, aux_sym_3783]
    linarith only [hC, aux_sym_7699, h_step_53896, h_step_42187]
  · have h_step_27673 : (1 : ℝ) ≤ 2 * a * H := by nlinarith
    have h_step_9755 : (1 : ℝ) ≤ k * (2 * R₀) := by nlinarith
    have aux_sym_5417 : Real.log (2 * a * H * k * (2 * R₀)) = Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      rw [show (2 : ℝ) * a * H * k * (2 * R₀) = (2 * a * H) * (k * (2 * R₀)) by ring,
        Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have h_step_11388 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have aux_sym_2961 : Real.log (2 * a * H) ≤ 3 * Θ := by
      have e1 : Real.log (2 * a * H) ≤ Real.log (2 * (2 * H)) := Real.log_le_log (by linarith) (by nlinarith)
      rw [Real.log_mul (x := 2) (y := 2 * H)  (by norm_num) (ne_of_gt (by linarith))] at e1
      linarith
    have h_step_53081 : (k : ℝ) * (2 * R₀) ≤ t ^ 2 := by
      have aux_sym_7635 : (k : ℝ) * (2 * R₀) ≤ k * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      have aux_sym_5959 := mul_le_mul_of_nonneg_right h_step_34656 ht.le
      have e : (k : ℝ) * (2 * (207 * Θ ^ 2 *  Real.sqrt M * t)) = k * (2 * (207 * Θ ^ 2 * Real.sqrt M)) * t := by
        ring
      have e2 : t * t = t ^ 2 := by ring
      linarith
    have hlt : Real.log (k * (2 * R₀)) ≤ 4 *  s := by
      have e1 : Real.log (k * (2 * R₀)) ≤ Real.log (t ^ 2) := Real.log_le_log (by linarith) h_step_53081
      have e2 : Real.log (t ^ 2) = 4 * Real.log s := by
        rw [aux_sym_1270, ← pow_mul, Real.log_pow]
        norm_num
      have aux_sym_7858 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have h_step_17229 : 0 ≤ Real.log (2 * a * H) + Real.log (k * (2 * R₀)) := by
      have := Real.log_nonneg h_step_27673
      have := Real.log_nonneg h_step_9755
      linarith
    have hc1 : 0 ≤ (k : ℝ) ^ 2 * (2 * (207 *  Θ ^ 2 * Real.sqrt M * t)) := by positivity
    have hy0 : 0 ≤ (k : ℝ) ^ 2 * (2 * R₀) *   Real.log (2 * a * H * k * (2 * R₀)) := by
      rw [aux_sym_5417]
      exact mul_nonneg (by positivity) h_step_17229
    have hy : (k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) ≤
        k ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s) := by
      rw [aux_sym_5417]
      have aux_sym_7635 : Real.log (2 * a * H) + Real.log (k * (2 * R₀)) ≤ 3 * Θ + 4 * s := by linarith
      have aux_sym_4725 := mul_le_mul (mul_le_mul_of_nonneg_left
        (show 2 * R₀ ≤ 2 * (207 * Θ ^ 2 * Real.sqrt M * t) by linarith) (sq_nonneg (k : ℝ))) aux_sym_7635 h_step_17229 hc1
      linarith
    have hC := mul_le_mul h_step_32698 hy hy0 h_step_29135
    have aux_sym_5959 : 3 * Θ + 4 * s ≤ 7 * Θ * s := by nlinarith
    have aux_sym_6145 := mul_le_mul aux_sym_1427 h_step_7801 h_step_35554 (by linarith)
    have c1 : 0 ≤ Θ ^ aux_sym_1629 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) := mul_nonneg h_step_29135 hc1
    have aux_sym_7167 := mul_le_mul_of_nonneg_left aux_sym_5959 c1
    have e1 : Θ ^ aux_sym_1629 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (7 * Θ * s) =
        2898 * Θ ^ (aux_sym_1629 + 3) * (k * t * s) * (k * Real.sqrt M) := by ring
    have c2 : 0 ≤ 2898 * Θ ^ (aux_sym_1629 + 3) * ((k : ℝ) * t * s) := by
      have := pow_nonneg h_step_23845.le (aux_sym_1629 + 3)
      have : 0 ≤ (k : ℝ) * t * s := by positivity
      positivity
    have aux_sym_4350 := mul_le_mul_of_nonneg_left aux_sym_6145 c2
    have e2 : 2898 * Θ ^ (aux_sym_1629 + 3) * ((k : ℝ) * t * s) * (s * M) = 2898 * Θ ^ (aux_sym_1629 + 3) * (k * M * t ^ 2) := by
      rw [show t ^ 2 = t * s ^ 2 by rw [← aux_sym_1270]; ring]
      ring
    have h_step_52102 := mul_le_mul_of_nonneg_right h_step_7291 h_step_1293
    have hn3 := mul_nonneg (pow_nonneg h_step_23845.le (aux_sym_1629 + 3)) h_step_1293
    have aux_sym_2158 : C * k ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀)) =
        C * ((k : ℝ) ^ 2 * (2 * R₀) * Real.log (2 * a * H * k * (2 * R₀))) := by ring
    have aux_sym_8077 : Θ ^ aux_sym_1629 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t)) * (3 * Θ + 4 * s)) =
        Θ ^ aux_sym_1629 * ((k : ℝ) ^ 2 * (2 * (207 * Θ ^ 2 * Real.sqrt M * t))) * (3 * Θ + 4 * s) := by ring
    rw [aux_sym_2158, aux_sym_3783]
    linarith only [hC, aux_sym_8077, aux_sym_7167, e1, aux_sym_4350, e2, h_step_52102, hn3]

end aux_sym_10207.aux_sym_5838.AuxNs5434.AuxNs887
