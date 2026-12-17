module
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.LogSqrtNs4
open aux_sym_9833

theorem aux_le_lem_2080 {T h τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ h) (hh : h ≤ T) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (T ^ 1000)⁻¹) :
    aux_sym_406 τ h ≤ 2 * (T ^ 375)⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_41466 : 0 < T := by linarith
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ (T ^ 750)⁻¹ := by
    calc τ ^ ((3 : ℝ) / 4) ≤ ((T ^ 1000)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = (T ^ 750)⁻¹ := by
          rw [Real.inv_rpow (pow_pos h_step_41466 1000).le, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le,
            ← Real.rpow_natCast T 750]
          norm_num
  have h2 : τ * h ≤ (T ^ 750)⁻¹ := by
    calc τ * h ≤ (T ^ 1000)⁻¹ * T := mul_le_mul hτ hh h0 (inv_nonneg.mpr (pow_pos h_step_41466 1000).le)
      _ ≤ (T ^ 750)⁻¹ := by
          rw [inv_mul_le_iff₀ (pow_pos h_step_41466 1000)]
          have e : T ^ 1000 * (T ^ 750)⁻¹ = T ^ 250 := by
            rw [show T ^ 1000 = T ^ 250 * T ^ 750 by ring, mul_assoc,
              mul_inv_cancel₀ (pow_pos h_step_41466 750).ne', mul_one]
          rw [e]
          exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h3 : (2 * (T ^ 375)⁻¹) ^ 2 = 4 * (T ^ 750)⁻¹ := by
    rw [mul_pow, inv_pow, ← pow_mul]
    norm_num
  have h4 : 0 ≤ 2 * (T ^ 375)⁻¹ := by
    have := (pow_pos h_step_41466 375).le
    positivity
  unfold aux_sym_406
  calc Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h) ≤ Real.sqrt ((2 * (T ^ 375)⁻¹) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [h3]; linarith)
    _ = 2 * (T ^ 375)⁻¹ := Real.sqrt_sq h4

theorem log_le_lem_782 {aux_sym_5427 T β P u : ℝ} (h_step_30095 : 100 ≤ aux_sym_5427) (hT : T = aux_sym_5427 ^ 30) (hβ : 1 ≤ β)
    (h_step_18580 : Real.log β ≤ T) (hP : 1 ≤ P) (h_step_44540 : P ≤ aux_sym_5427) (hu0 : 0 ≤ u) (hu : u ≤ 8 * P * β * T ^ 2) :
    Real.log (1 + u) ≤ T ^ 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have h_step_14996 : 0 < aux_sym_5427 := by linarith
  have h_step_45916 : 0 < β := by linarith
  have h_step_32618 : aux_sym_5427 ≤ T := by rw [hT]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_10464 : 1 ≤ T ^ 2 := one_le_pow₀ (by linarith)
  have hX : 1 ≤ aux_sym_5427 * β * T ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le aux_sym_9572 hβ) aux_sym_10464
  have hu' : u ≤ 8 * (aux_sym_5427 * β * T ^ 2) := by
    calc u ≤ 8 * P * β * T ^ 2 := hu
      _ ≤ 8 * aux_sym_5427 * β * T ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h_step_45916.le) (sq_nonneg T)
      _ = 8 * (aux_sym_5427 * β * T ^ 2) := by ring
  have hle : 1 + u ≤ 16 * aux_sym_5427 * β * T ^ 2 := by linarith
  have aux_sym_5417 : Real.log (1 + u) ≤ Real.log (16 * aux_sym_5427 * β * T ^ 2) :=
    Real.log_le_log (by linarith) hle
  have e : Real.log (16 * aux_sym_5427 * β * T ^ 2) = Real.log (16 * aux_sym_5427) + Real.log β + 2 * Real.log T := by
    rw [Real.log_mul (mul_pos (mul_pos (by norm_num) h_step_14996) h_step_45916).ne' (pow_pos aux_sym_4786 2).ne',
      Real.log_mul (mul_pos (by norm_num) h_step_14996).ne' h_step_45916.ne', Real.log_pow]
    push_cast
    ring
  have a1 : Real.log (16 * aux_sym_5427) ≤ 16 * T := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 16 * aux_sym_5427 by linarith)
    linarith
  have a2 : Real.log T ≤ T := by
    have := Real.log_le_sub_one_of_pos aux_sym_4786
    linarith
  have a3 : 19 * T ≤ T ^ 2 := by nlinarith
  linarith

theorem log_le_lem_857 {aux_sym_5427 T β : ℝ} (h_step_30095 : 100 ≤ aux_sym_5427) (hT : T = aux_sym_5427 ^ 30) (hβ : 1 ≤ β) :
    0 ≤ Real.log (8 * β * T ^ 2) ∧ Real.log (8 * β * T ^ 2) ≤ Real.log (β * aux_sym_5427 ^ 61) := by
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have aux_sym_10464 : T ^ 2 = aux_sym_5427 ^ 60 := by rw [hT]; ring
  have hY : 1 ≤ β * aux_sym_5427 ^ 60 := one_le_mul_of_one_le_of_one_le hβ (one_le_pow₀ aux_sym_9572)
  have hA : 1 ≤ 8 * β * T ^ 2 := by rw [aux_sym_10464]; linarith
  refine ⟨Real.log_nonneg hA, Real.log_le_log (by linarith) ?_⟩
  have k := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ aux_sym_5427 by linarith) (le_trans zero_le_one hY)
  rw [aux_sym_10464]
  linarith

theorem aux_le_lem_5933 {aux_sym_5427 T β τ d P u Γ q q' : ℝ} {c : ℕ} (h_step_30095 : 100 ≤ aux_sym_5427) (hT : T = aux_sym_5427 ^ 30) (hc : 1000 ≤ c)
    (h_step_49283 : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ aux_sym_5427) (hP : 1 ≤ P) (h_step_44540 : P ≤ aux_sym_5427) (hu0 : 0 ≤ u)
    (hu : u ≤ 8 * P * β * T ^ 2) (hΓ : (β * aux_sym_5427) ^ 3 ≤ Γ) (hq' : 0 ≤ q') (hq : q' * Γ ≤ q) :
    d * u * q' / q ≤ τ / 4 ∧ d * u * q' / q ≤ (aux_sym_5427 ^ 1000)⁻¹ := by
  have aux_sym_9572 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have h_step_14996 : 0 < aux_sym_5427 := by linarith
  have h_step_23329 : aux_sym_5427 ≤ T := by rw [hT]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_50869 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_36393 : T ^ 1000 ≤ β := le_trans (pow_le_pow_right₀ h_step_50869 hc) h_step_49283
  have h_step_10953 : 1 ≤ β := le_trans (one_le_pow₀ h_step_50869) h_step_36393
  have h_step_45916 : 0 < β := by linarith
  have h_step_44099 : 0 < Γ := lt_of_lt_of_le (pow_pos (mul_pos h_step_45916 h_step_14996) 3) hΓ
  have hu' : u ≤ 8 * aux_sym_5427 * β * T ^ 2 :=
    le_trans hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) h_step_45916.le) (sq_nonneg T))
  have hdu : d * u / Γ ≤ 8 * T ^ 2 / β ^ 2 := by
    rw [div_le_div_iff₀ h_step_44099 (pow_pos h_step_45916 2)]
    calc d * u * β ^ 2 ≤ aux_sym_5427 * (8 * aux_sym_5427 * β * T ^ 2) * β ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hd hu' hu0 h_step_14996.le) (sq_nonneg β)
      _ = 8 * T ^ 2 * (β ^ 3 * aux_sym_5427 ^ 2) := by ring
      _ ≤ 8 * T ^ 2 * (β ^ 3 * aux_sym_5427 ^ 3) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (pow_pos h_step_45916 3).le)
            (by positivity)
      _ = 8 * T ^ 2 * (β * aux_sym_5427) ^ 3 := by ring
      _ ≤ 8 * T ^ 2 * Γ := mul_le_mul_of_nonneg_left hΓ (by positivity)
  have hB : d * u * q' / q ≤ 8 * T ^ 2 / β ^ 2 := by
    rcases eq_or_lt_of_le hq' with h | h
    · rw [← h, mul_zero, zero_div]
      positivity
    · have aux_sym_2439 : 0 < q' * Γ := mul_pos h h_step_44099
      calc d * u * q' / q ≤ d * u * q' / (q' * Γ) :=
            div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg aux_sym_6653 hu0) hq') aux_sym_2439 hq
        _ = d * u / Γ := by rw [mul_comm q' Γ, mul_div_mul_right _ _ h.ne']
        _ ≤ 8 * T ^ 2 / β ^ 2 := hdu
  have h32 : 32 * T ^ 2 ≤ β := by
    calc 32 * T ^ 2 ≤ T ^ 998 * T ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_self_pow₀ h_step_50869 (by norm_num)))
            (sq_nonneg T)
      _ = T ^ 1000 := by ring
      _ ≤ β := h_step_36393
  have c1 : 8 * T ^ 2 / β ^ 2 ≤ τ / 4 := by
    calc 8 * T ^ 2 / β ^ 2 ≤ 1 / (4 * β) := by
          rw [div_le_div_iff₀ (pow_pos h_step_45916 2) (by linarith)]
          have := mul_le_mul_of_nonneg_right h32 h_step_45916.le
          linarith
      _ = β⁻¹ / 4 := by ring
      _ ≤ τ / 4 := by linarith
  have h_step_21241 : 8 * T ^ 2 * aux_sym_5427 ^ 1000 ≤ T ^ 1000 := by
    have a : T ^ 34 = aux_sym_5427 ^ 1000 * aux_sym_5427 ^ 20 := by rw [hT]; ring
    have b : 8 ≤ aux_sym_5427 ^ 20 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
    have c : T ^ 34 ≤ T ^ 998 := pow_le_pow_right₀ h_step_50869 (by norm_num)
    have k := mul_le_mul_of_nonneg_left b (pow_pos h_step_14996 1000).le
    have h_step_35166 : 8 * aux_sym_5427 ^ 1000 ≤ T ^ 998 := by linarith
    calc 8 * T ^ 2 * aux_sym_5427 ^ 1000 = T ^ 2 * (8 * aux_sym_5427 ^ 1000) := by ring
      _ ≤ T ^ 2 * T ^ 998 := mul_le_mul_of_nonneg_left h_step_35166 (sq_nonneg T)
      _ = T ^ 1000 := by ring
  have c2 : 8 * T ^ 2 / β ^ 2 ≤ (aux_sym_5427 ^ 1000)⁻¹ := by
    rw [← one_div, div_le_div_iff₀ (pow_pos h_step_45916 2) (pow_pos h_step_14996 1000)]
    have := le_self_pow₀ h_step_10953 (show (2 : ℕ) ≠ 0 by norm_num)
    linarith
  exact ⟨le_trans hB c1, le_trans hB c2⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.LogSqrtNs4
