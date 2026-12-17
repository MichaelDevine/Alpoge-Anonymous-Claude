module
public import Proofs.General.LogSqrtLt2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

set_option maxHeartbeats 400000 in
theorem aux_le_lem_538 {C₃ aux_sym_1340 h_step_33036 r rr o a ρ ε m C : ℝ} (h_step_28926 : |C₃| ≤ K) (h_step_256 : Θ ^ 100 * aux_sym_1340 ≤ η) (h_step_40939 : h_step_33036 ≤ aux_sym_1340)
    (h_step_30867 : 0 ≤ h_step_33036) (hr0 : 0 ≤ r) (hr : r ≤ n) (h_step_53053 : 0 ≤ rr) (h_step_12771 : rr ≤ h_step_41925) (h_step_6475 : 0 ≤ o)
    (h_step_52891 : o ≤ T ^ (-(1 / 2 : ℝ))) (ha : a = 7 / 5 * h) (h_step_36804 : 1 ≤ ρ) (hε : 0 ≤ ε) (hm : 1 ≤ m) (hC : |C₃| ≤ C) :
    (C₃ * (ε + 2 / T) + C₃ * h_step_33036 + C₃ * η * Real.sqrt (r * h_step_41925) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹) * m +
        C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_step_33036) ≤ (C * ε + Real.sqrt η) * m := by
  have hK' : C₃ ≤ K := (le_abs_self C₃).trans h_step_28926
  have h_step_43722 : C₃ ≤ C := (le_abs_self C₃).trans hC
  have key : ∀ x : ℝ, 0 ≤ x → C₃ * x ≤ K * x := fun x hx => mul_le_mul_of_nonneg_right hK' hx
  have hK1 := b.fld_568
  have hK0 : (0 : ℝ) ≤ K := by linarith
  have hΘ := b.aux_sym_1209
  have h_step_44881 := b.fld_1884
  have h_step_5602 := b.fld_583
  have hT := b.aux_lt_lem_14
  have h_step_47183 := b.aux_le_lem_5910
  have aux_sym_4786 : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  have hη := b.fld_2681
  have aux_sym_2439 : 0 ≤ Real.sqrt (rr + 1) := Real.sqrt_nonneg _
  have hq : Real.sqrt (rr + 1) ≤ Θ + 1 := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [h_step_12771, h_step_5602, hΘ, h_step_53053]
  have h_step_8675 : 2 * (Θ + 1) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have h_step_48209 : K ≤ K * Θ ^ 2 := le_mul_of_one_le_right hK0 (by nlinarith only [hΘ])
  have t1 : C₃ * (ε + 2 / T) ≤ C * ε + Real.sqrt η / 100 := by
    have h2 : C₃ * (2 / T) ≤ Real.sqrt η / 100 := by
      have h1 : C₃ * (2 / T) ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := by
        calc C₃ * (2 / T) ≤ K * (2 / T) := key _ (div_nonneg (by norm_num) hT.le)
          _ = (2 * K) * T⁻¹ := by ring
          _ ≤ (2 * K) * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_step_47183 (by linarith)
      exact h1.trans (b.sqrt_le_lem_37 (by linarith only [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ ^ 2 by nlinarith only [hΘ]) hK0]))
    rw [mul_add]; linarith only [h2, mul_le_mul_of_nonneg_right h_step_43722 hε]
  have aux_sym_7413 : C₃ * h_step_33036 ≤ Real.sqrt η / 100 := (key h_step_33036 h_step_30867).trans (b.sqrt_le_lem_25 h_step_256 h_step_40939 h_step_30867)
  have aux_sym_9222 : C₃ * η * Real.sqrt (r * h_step_41925) ≤ Real.sqrt η / 100 := by
    have hs : Real.sqrt (r * h_step_41925) ≤ h_step_41925 := by
      have h_step_8765 : r ≤ h_step_41925 := hr.trans b.aux_sym_9024
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith only [mul_le_mul_of_nonneg_right h_step_8765 (by linarith : (0 : ℝ) ≤ h_step_41925)]
    calc C₃ * η * Real.sqrt (r * h_step_41925) = C₃ * (η * Real.sqrt (r * h_step_41925)) := by ring
      _ ≤ K * (η * Real.sqrt (r * h_step_41925)) := key _ (mul_nonneg hη.le (Real.sqrt_nonneg _))
      _ ≤ K * (η * h_step_41925) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left   hs hη.le) hK0
      _ = K * η * h_step_41925 := by ring
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_95
  have aux_sym_8421 : C₃ * Real.sqrt (rr + 1) * o ≤ Real.sqrt η / 100 := by
    calc C₃ * Real.sqrt (rr + 1) * o = C₃ * (Real.sqrt (rr + 1) * o) := by ring
      _ ≤ K * (Real.sqrt (rr + 1) * o) := key _ (mul_nonneg aux_sym_2439 h_step_6475)
      _ = (K * Real.sqrt (rr + 1)) * o := by ring
      _ ≤ (K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h_step_52891 (mul_nonneg hK0 aux_sym_2439)
      _ ≤ Real.sqrt η / 100 :=
          b.sqrt_le_lem_37 (mul_le_mul_of_nonneg_left (hq.trans (by linarith)) hK0)
  have aux_sym_9739 : C₃ * T⁻¹ ≤ Real.sqrt η / 100 := by
    calc C₃ * T⁻¹ ≤ K * T⁻¹ := key _ aux_sym_4786
      _ ≤ K * T ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h_step_47183 hK0
      _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_37 h_step_48209
  have h_step_27875 : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hA : C₃ * (ε + 2 / T) + C₃ * h_step_33036 + C₃ * η * Real.sqrt (r * h_step_41925) + C₃ * Real.sqrt (rr + 1) * o + C₃ * T⁻¹ ≤
      C * ε + Real.sqrt η / 2 := by linarith only [t1, aux_sym_7413, aux_sym_9222, aux_sym_8421, aux_sym_9739, h_step_27875]
  have h_step_46942 : T ≤ a * ρ := by
    rw [ha]
    have h1 := b.aux_le_lem_4314
    linarith only [b.aux_le_lem_9575, h1, mul_le_mul_of_nonneg_left h_step_36804 (by linarith : (0 : ℝ) ≤ h)]
  have h_step_39480 : 0 < a * ρ := lt_of_lt_of_le hT h_step_46942
  have hinv : 1 / (a * ρ) ≤ T⁻¹ := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le hT h_step_46942
  have h_step_54353 : 0 ≤ Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_step_33036 :=
    add_nonneg (add_nonneg (mul_nonneg aux_sym_2439 (add_nonneg h_step_6475 aux_sym_4786)) (one_div_nonneg.mpr h_step_39480.le)) h_step_30867
  have hB : C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_step_33036) ≤ Real.sqrt η / 2 := by
    have s1 : K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ Real.sqrt η / 100 := by
      calc K * (Real.sqrt (rr + 1) * (o + T⁻¹)) ≤ K * (Real.sqrt (rr + 1) * (2 * T ^ (-(1 / 2 : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) aux_sym_2439) hK0
        _ = (2 * K * Real.sqrt (rr + 1)) * T ^ (-(1 / 2 : ℝ)) := by ring
        _ ≤ Real.sqrt η / 100 := b.sqrt_le_lem_37 (by
            linarith only [mul_le_mul_of_nonneg_left (show 2 * Real.sqrt (rr + 1) ≤ Θ ^ 2 by linarith only [hq, h_step_8675]) hK0])
    have s2 : K * (1 / (a * ρ)) ≤ Real.sqrt η / 100 :=
      (mul_le_mul_of_nonneg_left hinv hK0).trans
        ((mul_le_mul_of_nonneg_left h_step_47183 hK0).trans (b.sqrt_le_lem_37 h_step_48209))
    have aux_sym_7098 : K * h_step_33036 ≤ Real.sqrt η / 100 := b.sqrt_le_lem_25 h_step_256 h_step_40939 h_step_30867
    calc C₃ * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_step_33036)
        ≤ K * (Real.sqrt (rr + 1) * (o + T⁻¹) + 1 / (a * ρ) + h_step_33036) := key _ h_step_54353
      _ = K * (Real.sqrt (rr + 1) * (o + T⁻¹)) + K * (1 / (a * ρ)) + K * h_step_33036 := by ring
      _ ≤ Real.sqrt η / 2 := by linarith only [s1, s2, aux_sym_7098, h_step_27875]
  have hm0 : 0 ≤ m := by linarith
  calc _ ≤ (C * ε + Real.sqrt η / 2) * m + Real.sqrt η / 2 * m :=
        add_le_add (mul_le_mul_of_nonneg_right hA hm0)
          (hB.trans (le_mul_of_one_le_right (by linarith) hm))
    _ = (C * ε + Real.sqrt η) * m := by ring

theorem le_of_log_lem_24 {τ : ℝ} {E : ℕ} (hτ : h⁻¹ ≤ τ) (hlo : 3 * (n : ℝ) * Real.log Y ≤ E * Real.log 2) :
    10 * Y ^ n * T ≤ τ * (2 : ℝ) ^ E := by
  have hh := b.aux_le_lem_4314
  have aux_sym_8602 : 0 < h := by linarith
  have hT := b.aux_sym_5686
  have h_step_36435 := b.aux_lt_lem_1193
  have h_step_33655 : 0 < Y := lt_of_lt_of_le h_step_36435 b.fld_19
  have h_step_42554 : (10 : ℝ) ≤ h * T := by nlinarith
  have h_step_5984 := b.log_le_lem_156
  have aux_sym_2961 : 1 ≤ Real.log (h * T) := b.log_le_lem_547.trans b.aux_sym_10458
  have h_step_47382 : Real.log 10 ≤ Real.log (h * T) := Real.log_le_log (by norm_num) h_step_42554
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast b.fld_2754
  have h2n : 2 * Real.log Y ≤ n * Real.log Y := mul_le_mul_of_nonneg_right hn2 (by linarith)
  have hP0 : 0 < 10 * (h * T) * Y ^ n := by positivity
  have hP : 10 * (h * T) * Y ^ n ≤ (2 : ℝ) ^ E := by
    rw [← Real.log_le_log_iff hP0 (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) h_step_36435.ne', Real.log_pow, Real.log_pow]
    linarith only [hlo, h2n, h_step_47382, h_step_5984, aux_sym_2961]
  have e : 10 * Y ^ n * T = (10 * (h * T) * Y ^ n) * h⁻¹ := by
    rw [show 10 * (h * T) * Y ^ n * h⁻¹ = 10 * Y ^ n * T * (h * h⁻¹) by ring, mul_inv_cancel₀ aux_sym_8602.ne', mul_one]
  rw [e, mul_comm τ]
  exact mul_le_mul hP hτ (inv_nonneg.mpr aux_sym_8602.le) (by positivity)

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base
