module
public import Proofs.WittSubspace.Subspace2Poly118
public import Proofs.CoreArithmetic.Subspace2LogSqrtLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

private theorem log_lt_lem_4 {B₁ B₂ X k : ℝ} (h₁ : 0 ≤ B₁) (h₂ : 0 ≤ B₂) (hX : 1 ≤ X)
    (hk : (2 * B₁ + B₂ ^ 2 + 1) * X ≤ k) : B₁ * X + B₂ * Real.log (k + 1) < k := by
  by_contra h
  push_neg at h
  have core_arithmetic_exists_lem_758 : 0 ≤ k := le_trans (mul_nonneg (by positivity) (by linarith)) hk
  have hab := sqrt_le_lem_116 k (B₁ * X) B₂ core_arithmetic_exists_lem_758 h₂ h
  have h3 := mul_le_mul_of_nonneg_left hX (sq_nonneg B₂)
  linarith

theorem core_arithmetic_le_lem_2402 : IsLogLePred58 := by
  intro a s c n e d t m k X E Y ha hy N hA hak hd hm1 hmn hX hE hY h_step_hyp_43178 h_step_hyp_52664 hhy core_arithmetic_eq_lem_1694 hN
  have hA' : (wittSubspaceDef_436 s c n e d t : ℝ) ≤ a := by exact_mod_cast hA
  simp only [wittSubspaceDef_436] at hA'
  push_cast at hA'
  have hc : (0 : ℝ) < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · norm_num [h] at h_step_hyp_52664
    · exact_mod_cast h
  have h_lt_hyp_1910 : 0 < ha := by
    by_contra h
    push_neg at h
    have := mul_le_mul_of_nonneg_left h hc.le
    rw [mul_zero] at this
    linarith
  have h_step_hyp_61424 : (0 : ℝ) ≤ X := by linarith
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hMN : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hQ : (1 : ℝ) ≤ n := le_trans hM hMN
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have h_lt_hyp_2120 : (0 : ℝ) ≤ (a : ℝ) * X := mul_nonneg (Nat.cast_nonneg a) h_step_hyp_61424
  have core_arithmetic_exists_lem_758 : 0 ≤ k := le_trans h_lt_hyp_2120 hak
  have hL : 0 ≤ Real.log (k + 1) := Real.log_nonneg (by linarith)
  have h_le_hyp_13352 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hQ
  have h_step_hyp_19920 : (2 * (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * (1 + e)) +
      (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * e) ^ 2 + 1) * X ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_step_hyp_61424) hak
    have h1 : (0 : ℝ) ≤ (c : ℝ) * s + 2 * c * (1 + e) := by positivity
    linarith [sq_nonneg (2 * (c : ℝ) * e)]
  have h_le_hyp_13364 : (2 * ((c : ℝ) * s + 2 * c * (1 + e)) + (2 * (c : ℝ) * e) ^ 2 + 1) * X ≤ k := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_step_hyp_61424) hak
    have h1 : (0 : ℝ) ≤ 6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * (1 + e) := by positivity
    linarith [sq_nonneg (6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3 * e)]
  have h_eq_hyp_8858 := log_lt_lem_4 (by positivity) (by positivity) hX h_step_hyp_19920
  have h_eq_hyp_250 := log_lt_lem_4 (by positivity) (by positivity) hX h_le_hyp_13364
  refine ⟨fun h2 => ?_, ?_⟩
  ·
    have hk := core_arithmetic_eq_lem_1694 h2
    have h_mem_hyp_680 : 2 * (c : ℝ) * E ≤ 2 * c * ((1 + e) * X + e * Real.log (k + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have : (c : ℝ) * (s * X) < c * hy := by linarith
    exact lt_of_mul_lt_mul_left this hc.le
  ·
    have h_diff_hyp : 0 ≤ E + Y := by linarith
    have hG : (0 : ℝ) < c * (t + 1) := by positivity
    have h_step_hyp_48446 : 6 * ((c : ℝ) * (t + 1)) * (d * (n : ℝ) ^ 3 * (E + Y)) ≤ k := by
      have := mul_le_mul_of_nonneg_left h_step_hyp_43178
        (by positivity : (0 : ℝ) ≤ 6 * (c : ℝ) * (t + 1) * d * (n : ℝ) ^ 3)
      linarith
    have polynomial_rings_eq_lem_1442 : 0 ≤ k * ha := mul_nonneg core_arithmetic_exists_lem_758 h_lt_hyp_1910.le
    have hden : (((4 * d * (t + 1) : ℕ) : ℝ) + 1) = 4 * (d : ℝ) * (t + 1) + 1 := by push_cast; ring
    rw [hden]
    have h_ne_zero_hyp_1164 : (0 : ℝ) < 4 * (d : ℝ) * (t + 1) + 1 := by positivity
    have hp₁ : (d : ℝ) * hy / (4 * (d : ℝ) * (t + 1) + 1) ≤ k * ha / (4 * (t + 1)) + m * E := by
      rw [div_le_iff₀ h_ne_zero_hyp_1164]
      have h1 : (d : ℝ) * hy ≤ d * (k * ha + m * E) := mul_le_mul_of_nonneg_left hhy (by linarith)
      have h2 : (m : ℝ) * E * d ≤ m * E * (4 * (d : ℝ) * (t + 1) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_nonneg (by linarith : (0:ℝ) ≤ d) ht]) (by positivity)
      have h3 : k * ha / (4 * (t + 1)) * (4 * (d : ℝ) * (t + 1) + 1) =
          d * (k * ha) + k * ha / (4 * (t + 1)) := by
        field_simp
      have h4 : 0 ≤ k * ha / (4 * (t + 1)) := by positivity
      linarith
    have hch : ((m.choose 2 : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 / 2 := by
      rw [Nat.cast_choose_two ℝ m]
      have hm0 : (0 : ℝ) ≤ m := by linarith
      linarith [show (m : ℝ) * ((m : ℝ) - 1) = (m : ℝ) ^ 2 - m by ring]
    have h_mem_hyp_4310 : (0 : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hp₂ : ((m.choose 2 : ℕ) : ℝ) * N ≤ 2 * d * (m : ℝ) ^ 3 * (E + Y) := by
      have h1 := mul_le_mul_of_nonneg_left hN h_mem_hyp_4310
      have h2 := mul_le_mul_of_nonneg_right hch
        (by positivity : (0 : ℝ) ≤ 4 * d * m * (E + Y))
      linarith
    have hM3 : (m : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) hMN 3
    have hp₃ : (d : ℝ) * E + m * E + 2 * d * (m : ℝ) ^ 3 * (E + Y) ≤ 4 * (d * (n : ℝ) ^ 3 * (E + Y)) := by
      have h_le_hyp_1132 : (E + Y) * 1 ≤ (E + Y) * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_le_hyp_13352 h_diff_hyp
      have h1 : (d : ℝ) * E ≤ d * (E + Y) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h_eq_hyp_8490 : (d : ℝ) * ((E + Y) * 1) ≤ d * ((E + Y) * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left h_le_hyp_1132 (by linarith)
      have h_step_hyp_2524 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hQ (by norm_num)
      have h_step_hyp_43588 : (m : ℝ) ≤ d * (n : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_right hD (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
        linarith
      have h2 : (m : ℝ) * E ≤ d * (n : ℝ) ^ 3 * (E + Y) :=
        mul_le_mul h_step_hyp_43588 (by linarith) hE (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hM3 (by positivity : (0 : ℝ) ≤ 2 * d * (E + Y))
      linarith
    have hp₄ : 4 * ((d : ℝ) * (n : ℝ) ^ 3 * (E + Y)) ≤ 2 / 3 * (k / (c * (t + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ hG]
      linarith
    have h_step_hyp_33006 : k / (c * (t + 1)) ≤ k * ha / (t + 1) := by
      rw [div_le_div_iff₀ hG (by positivity)]
      have := mul_le_mul_of_nonneg_left h_step_hyp_52664 (by positivity : (0 : ℝ) ≤ k * (t + 1))
      linarith
    have hp₆ : k * ha / (4 * ((t : ℝ) + 1)) = 1 / 4 * (k * ha / (t + 1)) := by
      rw [one_div_mul_eq_div, div_div, mul_comm ((t : ℝ) + 1) 4]
    have h_step_hyp_58356 : 1 / ((t : ℝ) + 1) * k * ha = k * ha / (t + 1) := by
      rw [one_div_mul_eq_div, div_mul_eq_mul_div]
    have h_le_hyp_9876 : 0 ≤ k * ha / (t + 1) := by positivity
    rw [h_step_hyp_58356]
    linarith

end Arithmetic2.Roth.Subspace2
