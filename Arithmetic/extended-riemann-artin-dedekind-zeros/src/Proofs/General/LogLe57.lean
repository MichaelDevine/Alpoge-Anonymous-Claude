module
public import Proofs.NumberField.NumberFieldFinsetSumDefs

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs617

theorem log_le_lem_499 {T β Y d aux_sym_9065 : ℝ} {n R a cH aH aux_sym_4684 aux_sym_2428 c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β)
    (aux_sym_1538 : 1 ≤ d) (hd : d ≤ T) (h_step_18879 : 1 ≤ aux_sym_9065) (aux_sym_10160 : aux_sym_9065 ≤ T) (hR1 : 1 ≤ R) (hR : (R : ℝ) ≤ T + 1)
    (hY : 1 ≤ Y) (h_step_31605 : (β * T) ^ c ≤ Y) (hn : 1 ≤ n) (h_step_55190 : (n : ℝ) * Real.log Y ≤ T)
    (ha : a = 20 * aux_sym_2428 + 5) (h_step_52633 : aH = a * cH) (h_step_12493 : aux_sym_4684 = aH + a + 200) (h_step_10688 : 2 ≤ aux_sym_2428)
    (hc : 20 * (aH + 2 * a) ≤ c) :
    ((R : ℝ) + 2) * d ≤ T ^ 20 ∧
    ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * aux_sym_2428))⁻¹ / 2 ≤ 1 / 10 ∧
    60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * aux_sym_2428))⁻¹ ∧
    3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * aux_sym_2428))⁻¹ ∧
    Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 ∧
    50 * aux_sym_9065 * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ aux_sym_4684 ∧
    (50 * aux_sym_9065 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ aux_sym_4684 ∧
    16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 ∧
    100 * d ^ 2 * (T ^ (20 * aux_sym_2428))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) ∧
    (T ^ (20 * aux_sym_2428))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have h_step_18917 : ∀ k : ℕ, 0 < T ^ k := fun k => pow_pos aux_sym_4786 k
  have aux_sym_6653 : (0 : ℝ) ≤ d := by linarith
  have aux_sym_10464 : (10000 : ℝ) ≤ T ^ 2 := by nlinarith [mul_le_mul hT hT (by norm_num) aux_sym_4786.le]
  have ha0 : a ≠ 0 := by omega
  have h_step_31216 : T ^ a = T ^ (20 * aux_sym_2428) * T ^ 5 := by rw [ha, pow_add]
  have aux_sym_4735 : (100 : ℝ) ≤ T ^ (20 * aux_sym_2428) := hT.trans (le_self_pow₀ aux_sym_9572 (by omega))
  have hP : ((R : ℝ) + 1) * d ≤ 2 * T ^ 2 := by
    calc ((R : ℝ) + 1) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd aux_sym_6653 (by linarith)
      _ = 2 * T ^ 2 := by ring
  have hP0 : (0 : ℝ) ≤ ((R : ℝ) + 1) * d := mul_nonneg (by positivity) aux_sym_6653
  have h_step_25930 : 3600 * ((R : ℝ) + 1) * d ≤ T ^ 5 := by
    have h3 : (1000000 : ℝ) ≤ T ^ 3 := by nlinarith [mul_le_mul hT aux_sym_10464 (by norm_num) aux_sym_4786.le]
    calc 3600 * ((R : ℝ) + 1) * d = 3600 * (((R : ℝ) + 1) * d) := by ring
      _ ≤ 3600 * (2 * T ^ 2) := mul_le_mul_of_nonneg_left hP (by norm_num)
      _ = T ^ 2 * 7200 := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul_of_nonneg_left (by linarith) (h_step_18917 2).le
      _ = T ^ 5 := by ring
  have h1 : ((R : ℝ) + 2) * d ≤ T ^ 20 := by
    calc ((R : ℝ) + 2) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd aux_sym_6653 (by linarith)
      _ ≤ T * T * T := by
          nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ T by linarith) (mul_self_nonneg T)]
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h4 : 3600 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * aux_sym_2428))⁻¹ := by
    rw [h_step_31216, mul_inv]
    calc 3600 * ((R : ℝ) + 1) * d * ((T ^ (20 * aux_sym_2428))⁻¹ * (T ^ 5)⁻¹)
        = 3600 * ((R : ℝ) + 1) * d / T ^ 5 * (T ^ (20 * aux_sym_2428))⁻¹ := by ring
      _ ≤ 1 * (T ^ (20 * aux_sym_2428))⁻¹ :=
          mul_le_mul_of_nonneg_right ((div_le_one (h_step_18917 5)).2 h_step_25930) (inv_nonneg.2 (h_step_18917 _).le)
      _ = (T ^ (20 * aux_sym_2428))⁻¹ := one_mul _
  have hX : 0 ≤ ((R : ℝ) + 1) * d * (T ^ a)⁻¹ := mul_nonneg hP0 (inv_nonneg.2 (h_step_18917 a).le)
  have h3 : 60 * ((R : ℝ) + 1) * d * (T ^ a)⁻¹ ≤ (T ^ (20 * aux_sym_2428))⁻¹ := by linarith [h4, hX]
  have h2 : ((R : ℝ) + 1) * d * (T ^ a)⁻¹ + (T ^ (20 * aux_sym_2428))⁻¹ / 2 ≤ 1 / 10 := by
    have hE : (T ^ (20 * aux_sym_2428))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) aux_sym_4735
    linarith [h4, hX, hE]
  have h_step_45916 : 0 < β := by linarith
  have h_step_45884 : 1 ≤ β * T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_16801 : 0 < β * T := by linarith
  have h_step_12965 : T ≤ β * T := le_mul_of_one_le_left aux_sym_4786.le hβ
  have h_step_831 : β * T ^ a ≤ (β * T) ^ a := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hβ ha0) (h_step_18917 a).le
  have hG : (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ (aH + a) := by
    calc (β * T ^ a) ^ (cH + 1) ≤ ((β * T) ^ a) ^ (cH + 1) :=
          pow_le_pow_left₀ (mul_nonneg h_step_45916.le (h_step_18917 a).le) h_step_831 _
      _ = (β * T) ^ (aH + a) := by rw [← pow_mul, h_step_52633]; congr 1
  have h_step_41509 : 0 < (β * T ^ a) ^ (cH + 1) := pow_pos (mul_pos h_step_45916 (h_step_18917 a)) _
  have h5 : Real.log ((β * T ^ a) ^ (cH + 1) / (T ^ a)⁻¹) ≤ T ^ 20 := by
    rw [div_inv_eq_mul]
    have hXY : (β * T ^ a) ^ (cH + 1) * T ^ a ≤ Y := by
      calc (β * T ^ a) ^ (cH + 1) * T ^ a ≤ (β * T) ^ (aH + a) * (β * T) ^ a :=
            mul_le_mul hG (pow_le_pow_left₀ aux_sym_4786.le h_step_12965 a) (h_step_18917 a).le (pow_pos h_step_16801 _).le
        _ = (β * T) ^ (aH + 2 * a) := by rw [← pow_add]; congr 1; ring
        _ ≤ (β * T) ^ c := pow_le_pow_right₀ h_step_45884 (by omega)
        _ ≤ Y := h_step_31605
    calc Real.log ((β * T ^ a) ^ (cH + 1) * T ^ a) ≤ Real.log Y :=
          Real.log_le_log (mul_pos h_step_41509 (h_step_18917 a)) hXY
      _ ≤ (n : ℝ) * Real.log Y := le_mul_of_one_le_left (Real.log_nonneg hY) (by exact_mod_cast hn)
      _ ≤ T := h_step_55190
      _ ≤ T ^ 20 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have hQ : ∀ Q : ℝ, 0 ≤ Q → Q ≤ T ^ 200 → Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ aux_sym_4684 := by
    intro Q h_step_17208 hQ
    calc Q * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ 200 * (β * T) ^ (aH + a) :=
          mul_le_mul (hQ.trans (pow_le_pow_left₀ aux_sym_4786.le h_step_12965 200)) hG h_step_41509.le (pow_pos h_step_16801 _).le
      _ = (β * T) ^ aux_sym_4684 := by rw [← pow_add, h_step_12493]; congr 1; omega
  have hS : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * T ^ 2 → 50 * aux_sym_9065 * x ^ 2 * T ^ 20 ≤ T ^ 27 := by
    intro x hx0 hx
    have hx2 : x ^ 2 ≤ (3 * T ^ 2) ^ 2 := pow_le_pow_left₀ hx0 hx 2
    calc 50 * aux_sym_9065 * x ^ 2 * T ^ 20 ≤ 50 * T * (3 * T ^ 2) ^ 2 * T ^ 20 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul_of_nonneg_left aux_sym_10160 (by norm_num)) hx2 (sq_nonneg x) (by linarith))
            (h_step_18917 20).le
      _ = 450 * T ^ 25 := by ring
      _ ≤ T ^ 2 * T ^ 25 := mul_le_mul_of_nonneg_right (by linarith) (h_step_18917 25).le
      _ = T ^ 27 := by ring
  have hB0 : ∀ x : ℝ, 0 ≤ 50 * aux_sym_9065 * x ^ 2 * T ^ 20 := fun x =>
    mul_nonneg (mul_nonneg (by linarith) (sq_nonneg x)) (h_step_18917 20).le
  have aux_sym_10106 : 50 * aux_sym_9065 * (((R : ℝ) + 1) * d) ^ 2 * T ^ 20 * (β * T ^ a) ^ (cH + 1) ≤ (β * T) ^ aux_sym_4684 :=
    hQ _ (hB0 _) ((hS _ hP0 (by linarith)).trans (pow_le_pow_right₀ aux_sym_9572 (by norm_num)))
  have h7 : (50 * aux_sym_9065 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 * (β * T ^ a) ^ (cH + 1) ≤
      (β * T) ^ aux_sym_4684 := by
    refine hQ _ (sq_nonneg _) ?_
    calc (50 * aux_sym_9065 * (((R : ℝ) + 1) * d + 2) ^ 2 * T ^ 20) ^ 2 ≤ (T ^ 27) ^ 2 :=
          pow_le_pow_left₀ (hB0 _) (hS _ (by linarith) (by linarith)) 2
      _ = T ^ 54 := by ring
      _ ≤ T ^ 200 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
  have h_step_21241 : 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T ≤ 1 := by
    have h_step_29834 : (R : ℝ) * d ≤ 2 * T ^ 2 := by
      calc (R : ℝ) * d ≤ 2 * T * T := mul_le_mul (by linarith) hd aux_sym_6653 (by linarith)
        _ = 2 * T ^ 2 := by ring
    have hnum : 1600 * ((R : ℝ) * d) * T ^ 2 ≤ T ^ a := by
      calc 1600 * ((R : ℝ) * d) * T ^ 2 ≤ 1600 * (2 * T ^ 2) * T ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_29834 (by norm_num)) (h_step_18917 2).le
        _ = 3200 * T ^ 4 := by ring
        _ ≤ T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (h_step_18917 4).le
        _ = T ^ 6 := by ring
        _ ≤ T ^ a := pow_le_pow_right₀ aux_sym_9572 (by omega)
    calc 16 * (R : ℝ) * d * (100 * (T ^ a)⁻¹ * T) * T = 1600 * ((R : ℝ) * d) * T ^ 2 / T ^ a := by
          ring
      _ ≤ 1 := (div_le_one (h_step_18917 a)).2 hnum
  have h_step_256 : 100 * d ^ 2 * (T ^ (20 * aux_sym_2428))⁻¹ * √(T ^ 20) ≤ 1 / (4 * T) := by
    have hs : √(T ^ 20) = T ^ 10 := by
      rw [show T ^ 20 = (T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (h_step_18917 10).le
    have aux_sym_5488 : d ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
    have h_step_19183 : T ^ 15 ≤ T ^ (20 * aux_sym_2428) := pow_le_pow_right₀ aux_sym_9572 (by omega)
    rw [hs]
    calc 100 * d ^ 2 * (T ^ (20 * aux_sym_2428))⁻¹ * T ^ 10 = 100 * d ^ 2 * T ^ 10 / T ^ (20 * aux_sym_2428) := by ring
      _ ≤ 1 / (4 * T) := by
        rw [div_le_div_iff₀ (h_step_18917 _) (by linarith)]
        calc 100 * d ^ 2 * T ^ 10 * (4 * T) = 400 * (d ^ 2 * T ^ 11) := by ring
          _ ≤ 400 * (T ^ 2 * T ^ 11) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right aux_sym_5488 (h_step_18917 11).le) (by norm_num)
          _ = 400 * T ^ 13 := by ring
          _ ≤ T ^ 2 * T ^ 13 := mul_le_mul_of_nonneg_right (by linarith) (h_step_18917 13).le
          _ = T ^ 15 := by ring
          _ ≤ 1 * T ^ (20 * aux_sym_2428) := by rw [one_mul]; exact h_step_19183
  have h_step_42554 : (T ^ (20 * aux_sym_2428))⁻¹ ≤ ((T ^ 20) ^ 2)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (h_step_18917 _) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  exact ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩

end aux_sym_9833.Field.AuxNs305.AuxNs617
