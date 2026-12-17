module

public import Mathlib

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs259.AuxNs1388.AuxNs5652

private theorem aux_le_lem_7504 {x E e A B s C : ℝ} (hx : 0 ≤ x) (hE : 0 ≤ E) (hA : A ≤ s * B)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (h_step_2048 : s * E ≤ e) (hC : 2 * s ≤ C) :
    (2 * x + E) * A ≤ (C * x + e) * B := by
  calc (2 * x + E) * A ≤ (2 * x + E) * (s * B) := mul_le_mul_of_nonneg_left hA (by positivity)
    _ = (2 * s * x + s * E) * B := by ring
    _ ≤ (C * x + e) * B :=
        mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hC hx]) hB

private theorem log_sqrt_le_lem_9 {T Θ N C : ℝ} {M : ℕ} (aux_sym_9572 : 1 ≤ T) (hΘ : 100 ≤ Θ) (hN1 : 1 ≤ N)
    (hM : (M : ℝ) ≤ Θ) (h_step_15253 : Real.log T ≤ Θ) (hC : 15 ≤ C) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤
      Θ ^ C * N := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have aux_sym_6804 : (0 : ℝ) ≤ N := by linarith
  have hsN : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (le_self_pow₀ hN1 (by norm_num))
      _ = N := Real.sqrt_sq aux_sym_6804
  have h_step_51870 : 0 ≤ Θ * N := mul_nonneg h_step_23845 aux_sym_6804
  have h_step_48188 : 1 ≤ Θ * N := by
    have h := mul_le_mul h_step_36657 hN1 zero_le_one h_step_23845
    linarith
  have h_step_30514 : Real.sqrt ((M : ℝ) * N) ≤ Θ * N := by
    calc Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt ((Θ * N) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [mul_le_mul_of_nonneg_right hM aux_sym_6804,
            mul_le_mul_of_nonneg_left h_step_48188 h_step_51870])
      _ = Θ * N := Real.sqrt_sq h_step_51870
  have h_step_31917 : 0 ≤ Real.log T := Real.log_nonneg aux_sym_9572
  have h_step_7495 : 1 / T ≤ N := by
    rw [div_le_iff₀ aux_sym_4786]
    have h := mul_le_mul hN1 aux_sym_9572 zero_le_one aux_sym_6804
    linarith
  have h_step_2208 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) 11
  have ha := mul_le_mul_of_nonneg_left hsN (pow_nonneg h_step_23845 5)
  have hb : (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T ≤ (2 * Θ) ^ 11 * (Θ * N) * Θ :=
    mul_le_mul (mul_le_mul_of_nonneg_left h_step_30514 h_step_2208) h_step_15253 h_step_31917 (mul_nonneg h_step_2208 h_step_51870)
  have h_step_24849 : Θ ^ 15 ≤ Θ ^ C := by
    have h := Real.rpow_le_rpow_of_exponent_le h_step_36657 hC
    rwa [show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  have aux_sym_7726 : Θ ^ 5 ≤ Θ ^ 13 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have p0 : 1 ≤ Θ ^ 13 := one_le_pow₀ h_step_36657
  have p2 : 10000 ≤ Θ ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2
    norm_num at h
    linarith
  have hPN : 0 ≤ Θ ^ 13 * N := mul_nonneg (zero_le_one.trans p0) aux_sym_6804
  have key : 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N ≤ Θ ^ 15 * N := by
    have e1 : (2 * Θ) ^ 11 * (Θ * N) * Θ = 2048 * (Θ ^ 13 * N) := by ring
    have e2 : Θ ^ 15 * N = Θ ^ 2 * (Θ ^ 13 * N) := by ring
    rw [e1, e2]
    linarith [mul_le_mul_of_nonneg_right aux_sym_7726 aux_sym_6804, mul_le_mul_of_nonneg_right p0 aux_sym_6804,
      mul_le_mul_of_nonneg_right p2 hPN]
  calc _ ≤ 2 * (Θ ^ 5 * N) + (2 * Θ) ^ 11 * (Θ * N) * Θ + N := by linarith
    _ ≤ Θ ^ 15 * N := key
    _ ≤ Θ ^ C * N := mul_le_mul_of_nonneg_right h_step_24849 aux_sym_6804

private theorem aux_le_lem_8010 {T Θ : ℝ} {c : ℕ} (hc : 20000 ≤ c) (aux_sym_9572 : 1 ≤ T) (hΘ : 100 ≤ Θ)
    (aux_sym_7601 : Θ ^ c ≤ T) : (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have hu : Θ ^ 20 ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 20) ^ 1000 ≤ (T ^ (1 / 1000 : ℝ)) ^ 1000 := by
      rw [← pow_mul, ← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul aux_sym_4786.le]
      have h3 : (1 / 1000 : ℝ) * ((1000 : ℕ) : ℝ) = 1 := by norm_num
      rw [h3, Real.rpow_one]
      exact (pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601
    exact le_of_pow_le_pow_left₀ (by norm_num) (Real.rpow_nonneg aux_sym_4786.le _) h1
  have h2 : (2 * Θ) ^ 10 ≤ Θ ^ 20 := by
    have h_step_11716 : 2 * Θ ≤ Θ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ Θ) h_step_23845
      linarith
    calc (2 * Θ) ^ 10 ≤ (Θ ^ 2) ^ 10 := pow_le_pow_left₀ (by linarith) h_step_11716 10
      _ = Θ ^ 20 := by rw [← pow_mul]
  have aux_sym_4200 : (1 / 1000 : ℝ) + -(1 / 4 : ℝ) ≤ -((1 / 3 : ℝ) ^ 6) := by norm_num
  calc (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (h2.trans hu) (Real.rpow_nonneg aux_sym_4786.le _)
    _ = T ^ ((1 / 1000 : ℝ) + -(1 / 4 : ℝ)) := (Real.rpow_add aux_sym_4786 _ _).symm
    _ ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 aux_sym_4200

private theorem sqrt_le_lem_73 {T aux_sym_2312 : ℝ} {c : ℕ} (hT : (100 : ℝ) ^ c ≤ T)
    (h_step_55273 : 1000 * Real.sqrt aux_sym_2312 ≤ c) :
    3 * Real.sqrt aux_sym_2312 * T ^ (-((1 / 3 : ℝ) ^ 6)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : 0 < T := by linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have h_step_53566 : 6 * Real.log 2 ≤ Real.log 100 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2 ^ 6) (by norm_num : (2 : ℝ) ^ 6 ≤ 100)
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_step_10141 : (c : ℝ) * Real.log 100 ≤ Real.log T := by
    have h := Real.log_le_log (by positivity) hT
    rwa [Real.log_pow] at h
  have hw : 3 * Real.sqrt aux_sym_2312 ≤ T ^ (26 / 19683 : ℝ) := by
    rw [Real.rpow_def_of_pos aux_sym_4786]
    have h := Real.add_one_le_exp (Real.log T * (26 / 19683))
    linarith [mul_le_mul_of_nonneg_left h_step_53566 hc0,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le hc0]
  have aux_sym_4200 : -((1 / 3 : ℝ) ^ 9) = -((1 / 3 : ℝ) ^ 6) + 26 / 19683 := by norm_num
  rw [aux_sym_4200, Real.rpow_add aux_sym_4786, mul_comm (T ^ (-((1 / 3 : ℝ) ^ 6)))]
  exact mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg aux_sym_4786.le _)

theorem log_sqrt_le_lem_26 {T Θ N ε δ C aux_sym_2312 : ℝ} {M M₁ c : ℕ} (hc : 20000 ≤ c) (hT : (100 : ℝ) ^ c ≤ T)
    (hΘ : 100 ≤ Θ) (aux_sym_7601 : Θ ^ c ≤ T) (hN1 : 1 ≤ N) (hM : (M : ℝ) ≤ Θ) (hM₁ : 1 ≤ (M₁ : ℝ))
    (hKc : 0 < aux_sym_2312) (h_step_17673 : (M : ℝ) ≤ aux_sym_2312 * M₁) (h_step_15253 : Real.log T ≤ Θ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (hC : 15 ≤ C) (hCK : 2 * Real.sqrt aux_sym_2312 ≤ C) (h_step_55273 : 1000 * Real.sqrt aux_sym_2312 ≤ c) :
    2 * (Θ ^ 5 * Real.sqrt N) + (2 * Θ) ^ 11 * Real.sqrt ((M : ℝ) * N) * Real.log T + 1 / T ≤ Θ ^ C * N ∧
    ((2 * ε + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) + (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) *
        Real.sqrt ((M : ℝ) * N) ≤ (C * ε + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) ∧
    (2 * δ + T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) * Real.sqrt ((M : ℝ) * N) ≤
        (C * δ + T ^ (-((1 / 3 : ℝ) ^ 9))) * Real.sqrt ((M₁ : ℝ) * N) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_6804 : (0 : ℝ) ≤ N := by linarith
  have hsK : 0 ≤ Real.sqrt aux_sym_2312 := Real.sqrt_nonneg aux_sym_2312
  have hB0 : 0 ≤ Real.sqrt ((M₁ : ℝ) * N) := Real.sqrt_nonneg _
  have hA : Real.sqrt ((M : ℝ) * N) ≤ Real.sqrt aux_sym_2312 * Real.sqrt ((M₁ : ℝ) * N) := by
    rw [← Real.sqrt_mul hKc.le]
    apply Real.sqrt_le_sqrt
    linarith [mul_le_mul_of_nonneg_right h_step_17673 aux_sym_6804]
  have h_step_492 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_7413 : 0 ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := Real.rpow_nonneg aux_sym_4786.le _
  have h_step_52129 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_54353 : 0 ≤ (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) :=
    mul_nonneg (pow_nonneg (by linarith) 10) (Real.rpow_nonneg aux_sym_4786.le _)
  have hX := aux_le_lem_8010 hc aux_sym_9572 hΘ aux_sym_7601
  have h_step_33581 := sqrt_le_lem_73 hT h_step_55273
  refine ⟨log_sqrt_le_lem_9 aux_sym_9572 hΘ hN1 hM h_step_15253 hC, ?_, ?_⟩
  · have hE : Real.sqrt aux_sym_2312 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ))) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
        (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)) ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * ε + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)) +
          (2 * Θ) ^ 10 * T ^ (-(1 / 4 : ℝ)))) * Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := aux_le_lem_7504 hε (by linarith) hA hB0 hsK hE hCK
  · have hE : Real.sqrt aux_sym_2312 * (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))) ≤
        T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h := mul_le_mul_of_nonneg_left (show T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6))
        ≤ 3 * T ^ (-((1 / 3 : ℝ) ^ 6)) by linarith) hsK
      linarith
    calc _ = (2 * δ + (T ^ (-((1 / 3 : ℝ) ^ 5)) + T ^ (-((1 / 3 : ℝ) ^ 6)))) *
          Real.sqrt ((M : ℝ) * N) := by ring
      _ ≤ _ := aux_le_lem_7504 hδ (by linarith) hA hB0 hsK hE hCK

end aux_sym_10207.AuxNs259.AuxNs1388.AuxNs5652
