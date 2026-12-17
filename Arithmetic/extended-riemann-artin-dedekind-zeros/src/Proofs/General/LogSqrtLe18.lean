module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs5123

theorem aux_le_lem_6481 (d aux_sym_2031 aux_sym_3883 h_step_55577 : ℝ) (hd : 1 ≤ d) (h_step_4739 : 1 ≤ aux_sym_2031) (h_step_48370 : 1 ≤ aux_sym_3883) (h_step_10913 : 0 ≤ h_step_55577) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq h_step_53872 m h_step_4615 : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + aux_sym_2031 * Real.log x →
      0 ≤ h_step_53872 → h_step_53872 ≤ aux_sym_3883 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 → 0 ≤ h_step_4615 → h_step_4615 ≤ h_step_55577 →
      m * (2 * lq * (1 + 2 * lq)) * (Real.sqrt (d * m * h_step_53872 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1))) +
          h_step_4615 * (2 * x ^ 2) * (x * Real.sqrt (2 * d * (x + 3 * lq + 1))) ≤ x ^ 5 := by
  have aux_sym_6653 : 0 ≤ d := by linarith
  have h_step_10967 : 0 ≤ aux_sym_2031 := by linarith
  have h_step_22635 : 0 ≤ aux_sym_3883 := by linarith
  set C : ℝ := 210 * aux_sym_2031 ^ 2 * (11 * d * aux_sym_3883 + 22 * d * aux_sym_2031) + 44 * d * aux_sym_2031 * h_step_55577 with h_step_29206
  have aux_sym_9176 : 0 ≤ C := by positivity
  refine ⟨max 16 (C ^ 2 + 1), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro x hx lq h_step_53872 m h_step_4615 h_step_49658 hlq h_step_38502 h_step_37881 hm0 hm h_step_53489 h_step_28002
  have h_step_49250 : 16 ≤ x := le_trans (le_max_left _ _) hx
  have hxC : C ^ 2 + 1 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨y, hy0, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ x = y ^ 2 :=
    ⟨Real.sqrt x, Real.sqrt_nonneg _, (Real.sq_sqrt (by linarith)).symm⟩
  have h_step_8918 : 4 ≤ y := by nlinarith
  have h_step_32025 : C ≤ y := by nlinarith
  have aux_sym_5417 : Real.log (y ^ 2) ≤ 2 * y := by
    rw [Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < y)
    push_cast
    linarith
  have h_step_46413 : 0 ≤ Real.log (y ^ 2) := Real.log_nonneg (by nlinarith)
  have h_step_7931 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_step_33095 : 1 ≤ aux_sym_2031 * y := by nlinarith
  have hq : lq ≤ 3 * aux_sym_2031 * y := by nlinarith
  have aux_sym_5944 : h_step_53872 ≤ 2 * aux_sym_3883 * y := by nlinarith
  have h_step_28654 : m ≤ 5 * y ^ 4 := by
    have h1 : Real.log (y ^ 2) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
    have h2 : y ^ 2 * Real.log (y ^ 2) ^ 2 ≤ y ^ 2 * (4 * y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hs1 : Real.sqrt (d * m * h_step_53872 + 1) ≤ 11 * d * aux_sym_3883 * y ^ 3 := by
    have hA : d * m * h_step_53872 ≤ d * (5 * y ^ 4) * (2 * aux_sym_3883 * y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_28654 aux_sym_6653) aux_sym_5944 h_step_38502 (by positivity)
    have h_step_46295 : 1 ≤ d * aux_sym_3883 := one_le_mul_of_one_le_of_one_le hd h_step_48370
    have h_step_12382 : 1 ≤ y ^ 5 := one_le_pow₀ (by linarith)
    have hP : 1 ≤ d * aux_sym_3883 * y ^ 5 := one_le_mul_of_one_le_of_one_le h_step_46295 h_step_12382
    have hQ : 1 ≤ 11 * d * aux_sym_3883 * y := by
      have := one_le_mul_of_one_le_of_one_le h_step_46295 (by linarith : (1 : ℝ) ≤ y)
      linarith
    have hR : 11 * (d * aux_sym_3883 * y ^ 5) ≤ 11 * (d * aux_sym_3883 * y ^ 5) * (11 * d * aux_sym_3883 * y) :=
      le_mul_of_one_le_right (by positivity) hQ
    have hB : d * m * h_step_53872 + 1 ≤ (11 * d * aux_sym_3883 * y ^ 3) ^ 2 := by linarith
    calc Real.sqrt (d * m * h_step_53872 + 1) ≤ Real.sqrt ((11 * d * aux_sym_3883 * y ^ 3) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 11 * d * aux_sym_3883 * y ^ 3 := Real.sqrt_sq (by positivity)
  have aux_sym_4074 : y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * aux_sym_2031 * y ^ 3 := by
    have h_step_32435 : 1 ≤ y ^ 2 := by linarith
    have h_step_17688 : y * 1 ≤ y * y := mul_le_mul_of_nonneg_left (by linarith) hy0
    have e1 : 1 * y ^ 2 ≤ aux_sym_2031 * y ^ 2 := mul_le_mul_of_nonneg_right h_step_4739 (by positivity)
    have e2 : aux_sym_2031 * y ≤ aux_sym_2031 * (y * y) := mul_le_mul_of_nonneg_left (by linarith) h_step_10967
    have hI : y ^ 2 + 3 * lq + 1 ≤ 11 * aux_sym_2031 * y ^ 2 := by linarith
    have h2 : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ 2 * d * (11 * aux_sym_2031 * y ^ 2) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    have h_step_39998 : 1 ≤ 22 * d * aux_sym_2031 := by
      have := one_le_mul_of_one_le_of_one_le hd h_step_4739
      linarith
    have h3 : 22 * d * aux_sym_2031 * y ^ 2 ≤ 22 * d * aux_sym_2031 * y ^ 2 * (22 * d * aux_sym_2031) :=
      le_mul_of_one_le_right (by positivity) h_step_39998
    have hB : 2 * d * (y ^ 2 + 3 * lq + 1) ≤ (22 * d * aux_sym_2031 * y) ^ 2 := by linarith
    have hS : Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ 22 * d * aux_sym_2031 * y :=
      calc Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ Real.sqrt ((22 * d * aux_sym_2031 * y) ^ 2) :=
            Real.sqrt_le_sqrt hB
        _ = 22 * d * aux_sym_2031 * y := Real.sqrt_sq (by positivity)
    calc y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1)) ≤ y ^ 2 * (22 * d * aux_sym_2031 * y) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = 22 * d * aux_sym_2031 * y ^ 3 := by ring
  have hS1 := Real.sqrt_nonneg (d * m * h_step_53872 + 1)
  have hS2 := Real.sqrt_nonneg (2 * d * (y ^ 2 + 3 * lq + 1))
  have hB1 : 2 * lq * (1 + 2 * lq) ≤ 2 * (3 * aux_sym_2031 * y) * (1 + 2 * (3 * aux_sym_2031 * y)) := by
    have h := mul_le_mul hq hq h_step_49658 (by positivity)
    linarith
  have hT := add_le_add hs1 aux_sym_4074
  have h1 : m * (2 * lq * (1 + 2 * lq)) ≤ 5 * y ^ 4 * (2 * (3 * aux_sym_2031 * y) * (1 + 2 * (3 * aux_sym_2031 * y))) :=
    mul_le_mul h_step_28654 hB1 (by positivity) (by positivity)
  have h2 := mul_le_mul h1 hT (by positivity) (by positivity)
  have h3 : h_step_4615 * (2 * (y ^ 2) ^ 2) * (y ^ 2 * Real.sqrt (2 * d * (y ^ 2 + 3 * lq + 1))) ≤
      h_step_55577 * (2 * (y ^ 2) ^ 2) * (22 * d * aux_sym_2031 * y ^ 3) :=
    mul_le_mul (mul_le_mul_of_nonneg_right h_step_28002 (by positivity)) aux_sym_4074 (by positivity) (by positivity)
  have hK : 0 ≤ 30 * aux_sym_2031 * y ^ 8 * (11 * d * aux_sym_3883 + 22 * d * aux_sym_2031) := by positivity
  have h7 : 1 + 6 * aux_sym_2031 * y ≤ 7 * aux_sym_2031 * y := by linarith
  have h4 : 5 * y ^ 4 * (2 * (3 * aux_sym_2031 * y) * (1 + 2 * (3 * aux_sym_2031 * y))) *
      (11 * d * aux_sym_3883 * y ^ 3 + 22 * d * aux_sym_2031 * y ^ 3) ≤
      210 * aux_sym_2031 ^ 2 * (11 * d * aux_sym_3883 + 22 * d * aux_sym_2031) * y ^ 9 :=
    calc _ = 30 * aux_sym_2031 * y ^ 8 * (11 * d * aux_sym_3883 + 22 * d * aux_sym_2031) * (1 + 6 * aux_sym_2031 * y) := by ring
      _ ≤ 30 * aux_sym_2031 * y ^ 8 * (11 * d * aux_sym_3883 + 22 * d * aux_sym_2031) * (7 * aux_sym_2031 * y) :=
          mul_le_mul_of_nonneg_left h7 hK
      _ = _ := by ring
  have hy2 : 1 ≤ y ^ 2 := by linarith
  have h5 : h_step_55577 * (2 * (y ^ 2) ^ 2) * (22 * d * aux_sym_2031 * y ^ 3) ≤ 44 * d * aux_sym_2031 * h_step_55577 * y ^ 9 :=
    calc _ = 44 * d * aux_sym_2031 * h_step_55577 * y ^ 7 * 1 := by ring
      _ ≤ 44 * d * aux_sym_2031 * h_step_55577 * y ^ 7 * y ^ 2 := mul_le_mul_of_nonneg_left hy2 (by positivity)
      _ = _ := by ring
  have aux_sym_10106 : C * y ^ 9 ≤ y * y ^ 9 := mul_le_mul_of_nonneg_right h_step_32025 (by positivity)
  have h_step_21241 : (y ^ 2) ^ 5 = y * y ^ 9 := by ring
  have h_step_256 : 210 * aux_sym_2031 ^ 2 * (11 * d * aux_sym_3883 + 22 * d * aux_sym_2031) * y ^ 9 + 44 * d * aux_sym_2031 * h_step_55577 * y ^ 9 = C * y ^ 9 := by
    rw [h_step_29206]; ring
  linarith

end aux_sym_10207.AuxNs5123

end
