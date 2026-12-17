module

public import Proofs.General.LogSqrtLt2

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base

variable {T h Y h_step_41925 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y h_step_41925 Θ η s c K n)
include b

theorem aux_decl_136 {a ρ rr ν o h_step_441 M M' R₀ C₁ C₃ : ℝ} (ha : a = 7 / 5 * h) (h_step_36804 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ)
    (hM' : M' = M * (rr + 1)) (hM1 : 1 ≤ M) (h_step_12390 : 0 ≤ ν) (h_step_31467 : ν ^ 2 ≤ M * h_step_441) (h_step_6475 : 0 ≤ o) (h_step_6791 : o ≤ 1)
    (h_step_53053 : 0 ≤ rr) (h_step_12771 : rr ≤ h_step_41925) (h_step_29729 : R₀ = 0 ∨ 1 ≤ R₀) (hR₀ : R₀ ≤ a * ρ * (12 * K * Θ ^ 4) + 3)
    (h_step_52922 : R₀ ≤ h * T) (hC₁ : |C₁| ≤ K) :
    C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 + C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) +
        C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤
      (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (h_step_441 + 1) := by
  have hT := b.aux_sym_5686
  have h_step_23650 := b.aux_le_lem_4314
  have hΘ := b.aux_sym_1209
  have h_step_32399 := b.aux_le_lem_687
  have hK1 := b.fld_568
  have hK0 : 0 ≤ K := by linarith
  have h_step_23845 : 0 ≤ Θ := by linarith
  have aux_sym_4786 : 0 ≤ T := by linarith
  have h_step_12040 : 0 ≤ |C₁| := abs_nonneg _
  have h_step_36092 : 0 ≤ h_step_441 := by
    by_contra hneg
    push_neg at hneg
    nlinarith [sq_nonneg ν]
  have h_step_49943 : 1 ≤ M' := by rw [hM']; nlinarith
  have hP1 : 1 ≤ M' * ρ * (h_step_441 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_49943 h_step_36804) (by linarith)
  have h_step_11659 : h ≤ h * M' * ρ * (h_step_441 + 1) := by
    have e : h * M' * ρ * (h_step_441 + 1) = h * (M' * ρ * (h_step_441 + 1)) := by ring
    rw [e]
    exact le_mul_of_one_le_right (by linarith) hP1
  have h_step_54353 : 0 ≤ h * M' * ρ * (h_step_441 + 1) := by linarith
  have hsq : (ν + o + 1) ^ 2 ≤ 3 * (ν ^ 2 + o ^ 2 + 1) := by
    nlinarith [sq_nonneg (ν - o), sq_nonneg (ν - 1), sq_nonneg (o - 1)]
  have h_step_38745 : o ^ 2 ≤ 1 := by nlinarith
  have h_step_8978 : 0 ≤ M * h_step_441 := mul_nonneg (by linarith) h_step_36092
  have hS : (ν + o + 1) ^ 2 ≤ 6 * M * (h_step_441 + 1) := by nlinarith
  have h_step_54318 : 0 ≤ 7 / 5 * h * ρ * (rr + 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hQ : 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (h * M' * ρ * (h_step_441 + 1)) := by
    rw [hM']
    calc 7 / 5 * h * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 7 / 5 * h * ρ * (rr + 1) * (6 * M * (h_step_441 + 1)) :=
          mul_le_mul_of_nonneg_left hS h_step_54318
      _ = 42 / 5 * (h * (M * (rr + 1)) * ρ * (h_step_441 + 1)) := by ring
  have aux_sym_799 : C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 ≤ 42 / 5 * (|C₁| * (h * M' * ρ * (h_step_441 + 1))) := by
    have h_step_17208 : 0 ≤ a * ρ * (rr + 1) * (ν + o + 1) ^ 2 := by
      rw [ha]
      exact mul_nonneg h_step_54318 (sq_nonneg _)
    calc C₁ * a * ρ * (rr + 1) * (ν + o + 1) ^ 2 = C₁ * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := by ring
      _ ≤ |C₁| * (a * ρ * (rr + 1) * (ν + o + 1) ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) h_step_17208
      _ ≤ |C₁| * (42 / 5 * (h * M' * ρ * (h_step_441 + 1))) := mul_le_mul_of_nonneg_left (by rw [ha]; exact hQ) h_step_12040
      _ = 42 / 5 * (|C₁| * (h * M' * ρ * (h_step_441 + 1))) := by ring
  have hb2 : K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ ^ 8 := by
    have h_step_26633 : 0 ≤ Θ ^ 4 := pow_nonneg h_step_23845 4
    have hpos : 0 ≤ 12 * K * Θ ^ 4 + 1 := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) h_step_26633) zero_le_one
    have s0 : 12 * K * Θ ^ 4 + 1 ≤ 12 * Θ * Θ ^ 4 + 1 := by nlinarith [mul_le_mul_of_nonneg_right h_step_32399 h_step_26633]
    have s1 : K * (12 * K * Θ ^ 4 + 1) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) := mul_le_mul h_step_32399 s0 hpos h_step_23845
    have aux_sym_7098 : Θ ^ 2 ≤ Θ ^ 7 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have aux_sym_9858 : 100 * Θ ^ 7 ≤ Θ ^ 8 := by
      have e : Θ ^ 8 = Θ * Θ ^ 7 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hΘ (pow_nonneg h_step_23845 7)
    have aux_sym_4813 : 0 ≤ Θ ^ 7 := pow_nonneg h_step_23845 7
    calc K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) ≤ Θ * (12 * Θ * Θ ^ 4 + 1) * (2 * Θ) :=
          mul_le_mul_of_nonneg_right s1 (by linarith)
      _ = 24 * Θ ^ 7 + 2 * Θ ^ 2 := by ring
      _ ≤ Θ ^ 8 := by linarith
  have h_step_39621 : Θ ^ 8 ≤ h := ((b.aux_le_lem_8722 (by norm_num)).trans b.aux_le_lem_9971).trans b.aux_le_lem_9575
  have aux_sym_4050 : C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) ≤ h * M' * ρ * (h_step_441 + 1) := by
    rcases h_step_29729 with h0 | h1
    · rw [h0]
      simp only [mul_zero, zero_mul, zero_div]
      exact h_step_54353
    have hD : 140 ≤ a * ρ := by
      rw [ha]
      have := mul_le_mul_of_nonneg_left h_step_36804 (by linarith : (0 : ℝ) ≤ 7 / 5 * h)
      linarith [b.aux_le_lem_9575]
    have h_step_14704 : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
    have hL : Real.log (2 * R₀) ≤ 2 * Θ := by
      have l1 : Real.log (2 * R₀) ≤ Real.log (2 * (h * T)) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) b.aux_lt_lem_1193.ne'] at l1
      have aux_sym_1247 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith [b.log_le_lem_474, b.fld_583, b.fld_1884]
    have h_step_30612 : R₀ / (a * ρ) ≤ 12 * K * Θ ^ 4 + 1 := by
      rw [div_le_iff₀ (by linarith)]
      have e : (12 * K * Θ ^ 4 + 1) * (a * ρ) = a * ρ * (12 * K * Θ ^ 4) + a * ρ := by ring
      rw [e]
      linarith
    have h_step_47673 : 0 ≤ R₀ / (a * ρ) := div_nonneg (by linarith) (by linarith)
    have h_step_33655 : 0 ≤ R₀ / (a * ρ) * Real.log (2 * R₀) := mul_nonneg h_step_47673 h_step_14704
    have hY : R₀ / (a * ρ) * Real.log (2 * R₀) ≤ (12 * K * Θ ^ 4 + 1) * (2 * Θ) :=
      mul_le_mul h_step_30612 hL h_step_14704 (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg h_step_23845 4)) zero_le_one)
    calc C₁ * R₀ * Real.log (2 * R₀) / (a * ρ) = C₁ * (R₀ / (a * ρ) * Real.log (2 * R₀)) := by ring
      _ ≤ |C₁| * (R₀ / (a * ρ) * Real.log (2 * R₀)) := mul_le_mul_of_nonneg_right (le_abs_self _) h_step_33655
      _ ≤ K * ((12 * K * Θ ^ 4 + 1) * (2 * Θ)) := mul_le_mul hC₁ hY h_step_33655 hK0
      _ = K * (12 * K * Θ ^ 4 + 1) * (2 * Θ) := by ring
      _ ≤ h * M' * ρ * (h_step_441 + 1) := (hb2.trans h_step_39621).trans h_step_11659
  have h_step_26730 : 0 ≤ Real.log (h * T ^ 2) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le h_step_23650 (one_le_pow₀ (by linarith)))
  have h_step_23698 : Real.log (h * T ^ 2) ≤ 2 * Θ := by
    have e : h * T ^ 2 = (h * T) * T := by ring
    rw [e, Real.log_mul b.aux_lt_lem_1193.ne' (by linarith)]
    linarith [b.log_le_lem_474, b.log_le_lem_407, b.fld_583]
  have hr1 : 0 ≤ rr + 1 := by linarith
  have aux_sym_4352 : (rr + 1) ^ 2 ≤ (2 * Θ) ^ 2 := pow_le_pow_left₀ hr1 (by linarith [b.fld_583, b.fld_1884]) 2
  have aux_sym_2979 : 0 ≤ T ^ 6 := pow_nonneg aux_sym_4786 6
  have h_step_1054 : 0 ≤ (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) := mul_nonneg (mul_nonneg (sq_nonneg _) aux_sym_2979) h_step_26730
  have aux_sym_5944 : (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ (2 * Θ) ^ 2 * T ^ 6 * (2 * Θ) :=
    mul_le_mul (mul_le_mul_of_nonneg_right aux_sym_4352 aux_sym_2979) h_step_23698 h_step_26730 (mul_nonneg (sq_nonneg _) aux_sym_2979)
  have h_step_52102 : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) ≤ T ^ 7 := by
    have e : K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) = 8 * K * Θ ^ 3 * T ^ 6 := by ring
    have h_step_7507 : 0 ≤ Θ ^ 3 := pow_nonneg h_step_23845 3
    have a1 : 8 * K * Θ ^ 3 ≤ 8 * Θ * Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_right h_step_32399 h_step_7507
      calc 8 * K * Θ ^ 3 = 8 * (K * Θ ^ 3) := by ring
        _ ≤ 8 * (Θ * Θ ^ 3) := by linarith
        _ = 8 * Θ * Θ ^ 3 := by ring
    have a2 : 8 * Θ * Θ ^ 3 ≤ Θ ^ 5 := by
      have aux_sym_6595 : Θ ^ 5 = Θ * (Θ * Θ ^ 3) := by ring
      rw [aux_sym_6595]
      have := mul_le_mul_of_nonneg_right (by linarith : (8 : ℝ) ≤ Θ) (mul_nonneg h_step_23845 h_step_7507)
      calc 8 * Θ * Θ ^ 3 = 8 * (Θ * Θ ^ 3) := by ring
        _ ≤ Θ * (Θ * Θ ^ 3) := this
    have a3 : Θ ^ 5 ≤ s := b.aux_le_lem_8722 (by norm_num)
    have h_step_21241 : 8 * K * Θ ^ 3 ≤ T := by linarith [b.aux_le_lem_9971]
    rw [e]
    calc 8 * K * Θ ^ 3 * T ^ 6 ≤ T * T ^ 6 := mul_le_mul_of_nonneg_right h_step_21241 aux_sym_2979
      _ = T ^ 7 := by ring
  have h_step_6786 : T ^ 7 ≤ h := (pow_le_pow_right₀ (by linarith) (by norm_num : 7 ≤ 100)).trans b.fld_2143
  have aux_sym_393 : C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2) ≤ h * M' * ρ * (h_step_441 + 1) := by
    calc C₁ * (rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)
        = C₁ * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := by ring
      _ ≤ |C₁| * ((rr + 1) ^ 2 * T ^ 6 * Real.log (h * T ^ 2)) := mul_le_mul_of_nonneg_right (le_abs_self _) h_step_1054
      _ ≤ K * ((2 * Θ) ^ 2 * T ^ 6 * (2 * Θ)) := mul_le_mul hC₁ aux_sym_5944 h_step_1054 hK0
      _ ≤ h * M' * ρ * (h_step_441 + 1) := (h_step_52102.trans h_step_6786).trans h_step_11659
  have aux_sym_3783 : (9 * |C₁| + |C₃| + 2) * h * M' * ρ * (h_step_441 + 1) =
      9 * (|C₁| * (h * M' * ρ * (h_step_441 + 1))) + |C₃| * (h * M' * ρ * (h_step_441 + 1)) + 2 * (h * M' * ρ * (h_step_441 + 1)) := by
    ring
  rw [aux_sym_3783]
  have p1 := mul_nonneg h_step_12040 h_step_54353
  have p2 := mul_nonneg (abs_nonneg C₃) h_step_54353
  linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5500.Base
