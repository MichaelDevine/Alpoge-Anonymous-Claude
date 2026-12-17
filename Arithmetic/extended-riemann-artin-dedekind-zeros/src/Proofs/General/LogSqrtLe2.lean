module
public import Proofs.General.Log24

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.AuxNs569.AuxNs2514

open aux_sym_9833 aux_sym_10207

variable {C₀ C aux_sym_10149 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : AuxStruct286} {h ε Θ : ℝ} {n κ aux_sym_7106 N : ℕ}
  (H : AuxNs2514 C₀ C aux_sym_10149 ϑ B K ce x sc h ε Θ n κ aux_sym_7106 N)
include H

theorem aux_lem_14459 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9)) ≤
    sqrtDef C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
  have hk := H.aux_le_lem_10672
  have hn := H.aux_sym_1418
  have hl := H.log_le_lem_696
  have hε0 := H.aux_lt_lem
  have hC := H.hC
  have hq : 1 ≤ ((n : ℝ) + 1) * n * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) hn) hl
  have hL : Real.log ε⁻¹ + 2 ≤ (2 * C₀ + 10) * Real.log n := by rw [H.log_eq_lem_63]; nlinarith
  have hA : Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) ≤
      Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg N),
      ← Real.sqrt_mul (show (0 : ℝ) ≤ 2 * C₀ + 10 by linarith [H.hC₀])]
    apply Real.sqrt_le_sqrt
    have hp : 0 ≤ (κ : ℝ) * N * (n + 1) * n := by positivity
    calc (N : ℝ) * ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2))
        = ((κ : ℝ) * N * (n + 1) * n) * (Real.log ε⁻¹ + 2) := by ring
      _ ≤ ((κ : ℝ) * N * (n + 1) * n) * ((2 * C₀ + 10) * Real.log n) := mul_le_mul_of_nonneg_left hL hp
      _ = (2 * C₀ + 10) * ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  have aux_sym_10106 : (n : ℝ) ^ 6 * ε ≤ 1 := by
    have hr := H.aux_lt_lem_204
    have hr1 := H.aux_le_lem_5555
    rw [H.aux_eq_lem_1858, div_pow, ← mul_div_assoc, div_le_one (pow_pos (pow_pos H.aux_sym_974 4) 2)]
    calc (n : ℝ) ^ 6 * ((n : ℝ) ^ (-C₀)) ^ 2 ≤ (n : ℝ) ^ 6 * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hr.le hr1) (by positivity)
      _ = (n : ℝ) ^ 6 := by ring
      _ ≤ ((n : ℝ) ^ 4) ^ 2 := by rw [← pow_mul]; exact pow_le_pow_right₀ hn (by norm_num)
  have h_step_12062 : (κ : ℝ) * N ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    calc (κ : ℝ) * N = (κ : ℝ) * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (((n : ℝ) + 1) * n * Real.log n) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hB : Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤
      Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N),
      Real.sq_sqrt (mul_nonneg hε0.le (Nat.cast_nonneg κ))]
    calc (N : ℝ) * ((n : ℝ) ^ 3) ^ 2 * (ε * κ) = ((n : ℝ) ^ 6 * ε) * ((κ : ℝ) * N) := by ring
      _ ≤ 1 * ((κ : ℝ) * N) := mul_le_mul_of_nonneg_right aux_sym_10106 (by positivity)
      _ ≤ _ := by rw [one_mul]; exact h_step_12062
  have hNX : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := by
    have : (1 : ℝ) ≤ κ * (((n : ℝ) + 1) * n * Real.log n) := one_le_mul_of_one_le_of_one_le hk hq
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * ((κ : ℝ) * (((n : ℝ) + 1) * n * Real.log n)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (κ : ℝ) * N * (n + 1) * n * Real.log n := by ring
  have hC' : Real.sqrt N * (C * aux_sym_7357.aux_decl_302 sc 9) ≤ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by
    calc Real.sqrt N * (C * aux_sym_7357.aux_decl_302 sc 9) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) * (C * 1) :=
          mul_le_mul (Real.sqrt_le_sqrt hNX) (mul_le_mul_of_nonneg_left H.aux_le_lem_9782 hC.le)
            (mul_nonneg hC.le H.aux_sym_4207) (Real.sqrt_nonneg _)
      _ = C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by ring
  calc Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9))
      = Real.sqrt N * Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        C * (Real.sqrt N * (n : ℝ) ^ 3 * Real.sqrt (ε * κ)) + Real.sqrt N * (C * aux_sym_7357.aux_decl_302 sc 9) := by ring
    _ ≤ Real.sqrt (2 * C₀ + 10) * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) +
        C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) :=
      add_le_add (add_le_add hA (mul_le_mul_of_nonneg_left hB hC.le)) hC'
    _ = sqrtDef C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) := by unfold sqrtDef; ring

theorem log_sqrt_le_lem_61 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) := by
  have hk := H.aux_le_lem_10672
  have hn := H.aux_sym_1418
  have hl : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg H.aux_le_lem_10365
  have h1 : 1 ≤ Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) := by
    rw [Real.one_le_sqrt]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hk (by linarith)) hn) (by linarith)
  have h2 : 0 ≤ C * n ^ 3 * Real.sqrt (ε * κ) :=
    mul_nonneg (mul_nonneg H.hC.le (by positivity)) (Real.sqrt_nonneg _)
  have h3 : 0 ≤ C * aux_sym_7357.aux_decl_302 sc 9 := mul_nonneg H.hC.le H.aux_sym_4207
  have h4 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg H.hC.le (Real.rpow_nonneg (by linarith [H.aux_le_lem_5472]) _)
  linarith

theorem aux_sym_33 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log ((κ : ℝ) * n))) +
    sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
    auxDef_13041 C₀ C aux_sym_10149 * h * ((κ : ℝ) * N * (n + 1)) * n ^ 2 * Real.log n := by
  have aux_sym_8602 : (0 : ℝ) ≤ h := by linarith [H.aux_le_lem_4314]
  have hC := H.hC
  have hk := H.aux_le_lem_10672
  have hn := H.aux_sym_1418
  have hl := H.log_le_lem_696
  have hN := H.aux_le_lem_7922
  have h3 : 0 < auxDef_3527 C₀ aux_sym_10149 := by unfold auxDef_3527; have := abs_nonneg aux_sym_10149; linarith [H.hC₀]
  have hM1 : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk hN) (by linarith)
  have hW : (1 : ℝ) ≤ (κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hn)) hl
  have hP : 0 ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le aux_sym_8602) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log ((κ : ℝ) * n))) ≤
      C * auxDef_3527 C₀ aux_sym_10149 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log ((κ : ℝ) * n)))
        = C * h * ((κ : ℝ) * N * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log ((κ : ℝ) * n)) := by ring
      _ ≤ C * h * ((κ : ℝ) * N * (n + 1)) * n * (auxDef_3527 C₀ aux_sym_10149 * n * Real.log n) :=
        mul_le_mul_of_nonneg_left H.log_le_lem_845 hP
      _ = C * auxDef_3527 C₀ aux_sym_10149 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
  have s2 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by
    rw [one_mul]; exact H.log_le_lem_138.trans (le_mul_of_one_le_right aux_sym_8602 hW)
  have aux_sym_5944 : 0 ≤ h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n) := mul_nonneg aux_sym_8602 (by linarith)
  have hc : C * auxDef_3527 C₀ aux_sym_10149 + 1 ≤ auxDef_13041 C₀ C aux_sym_10149 := by unfold auxDef_13041; nlinarith [sq_nonneg (sqrtDef C₀ C)]
  calc _ ≤ C * auxDef_3527 C₀ aux_sym_10149 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) +
        1 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := add_le_add s1 s2
    _ = (C * auxDef_3527 C₀ aux_sym_10149 + 1) * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := by ring
    _ ≤ auxDef_13041 C₀ C aux_sym_10149 * (h * ((κ : ℝ) * N * (n + 1) * n ^ 2 * Real.log n)) := mul_le_mul_of_nonneg_right hc aux_sym_5944
    _ = _ := by ring

theorem log_le_lem_187 : auxDef_13103 C₀ C ϑ B * Real.log n ≤ n := by
  have hC := H.hC
  have hb : 0 ≤ |B| / ϑ := div_nonneg (abs_nonneg B) H.aux_sym_4395.le
  have aux_sym_4074 := Real.sqrt_nonneg (2 * C₀ + 10)
  have h4 : 0 ≤ auxDef_13103 C₀ C ϑ B := by
    unfold auxDef_13103 sqrtDef; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have aux_sym_1930 : (0 : ℝ) ≤ n := H.aux_sym_974.le
  have aux_sym_5417 : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_rpow_div aux_sym_1930 (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.sqrt_eq_rpow]; linarith
  have hs : 2 * auxDef_13103 C₀ C ϑ B ≤ Real.sqrt n := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have := H.aux_sym_6924; nlinarith
  calc auxDef_13103 C₀ C ϑ B * Real.log n ≤ auxDef_13103 C₀ C ϑ B * (2 * Real.sqrt n) := mul_le_mul_of_nonneg_left aux_sym_5417 h4
    _ = (2 * auxDef_13103 C₀ C ϑ B) * Real.sqrt n := by ring
    _ ≤ Real.sqrt n * Real.sqrt n := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = n := Real.mul_self_sqrt aux_sym_1930

theorem aux_le_lem_46 : 10 * Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) * Real.log sc.T ≤
    (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
  have hN := H.aux_le_lem_7922
  have hn := H.aux_sym_1418
  have hk := H.aux_le_lem_10672
  have hC := H.hC
  have hM1 : (N : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by
    calc (N : ℝ) = 1 * N * 1 := by ring
      _ ≤ (κ : ℝ) * N * (n + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk (by positivity)) (by linarith) (by norm_num) (by positivity)
  have aux_sym_7333 : (0 : ℝ) ≤ (κ : ℝ) * N * (n + 1) := by positivity
  have e1 : Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n) =
      Real.sqrt ((κ : ℝ) * N * (n + 1)) * Real.sqrt (n * Real.log n) := by
    rw [← Real.sqrt_mul aux_sym_7333]; congr 1; ring
  have hnl : Real.sqrt (n * Real.log n) ≤ n :=
    calc Real.sqrt (n * Real.log n) ≤ Real.sqrt ((n : ℝ) * n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left H.log_le_lem_518 (by linarith))
      _ = n := Real.sqrt_mul_self (by linarith)
  have h_step_33655 : 0 ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_nonneg _
  have h_step_21492 : Real.sqrt N ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) := Real.sqrt_le_sqrt hM1
  have ho : C * sc.T ^ (-(49 / 50 : ℝ)) ≤ C := by
    have : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos H.aux_le_lem_5472 (by norm_num)
    nlinarith
  have h_step_6475 : 0 ≤ C * sc.T ^ (-(49 / 50 : ℝ)) :=
    mul_nonneg hC.le (Real.rpow_nonneg (by linarith [H.aux_le_lem_5472]) _)
  have h2 : 0 ≤ sqrtDef C₀ C := by unfold sqrtDef; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have a1 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9)) ≤
      sqrtDef C₀ C * (Real.sqrt ((κ : ℝ) * N * (n + 1)) * n) := by
    refine H.aux_lem_14459.trans ?_
    rw [e1]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnl h_step_33655) h2
  have a2 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤ Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) :=
    mul_le_mul h_step_21492 (by linarith) (by linarith) h_step_33655
  have a3 : Real.sqrt ((κ : ℝ) * N * (n + 1)) * (C + 1) ≤ (C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ C + 1) h_step_33655) (by linarith : (0 : ℝ) ≤ n - 1)]
  have h_step_7688 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
      (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1) ≤
      (sqrtDef C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by
    have := add_le_add a1 a2
    nlinarith
  have h_step_37385 : 0 ≤ Real.log sc.T := Real.log_nonneg H.aux_le_lem_5472
  have hK : 10 * (sqrtDef C₀ C + C + 1) * Real.log sc.T ≤ n := by
    have hp : 0 ≤ 10 * (sqrtDef C₀ C + C + 1) := by linarith
    have h_step_17229 : 0 ≤ Real.log n := by linarith [H.log_le_lem_696]
    calc 10 * (sqrtDef C₀ C + C + 1) * Real.log sc.T ≤ 10 * (sqrtDef C₀ C + C + 1) * (|B| / ϑ * Real.log n) :=
          mul_le_mul_of_nonneg_left H.aux_sym_4668 hp
      _ ≤ 10 * (sqrtDef C₀ C + C + 1) * ((|B| / ϑ + 1) * Real.log n) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hp
      _ = auxDef_13103 C₀ C ϑ B * Real.log n := by unfold auxDef_13103; ring
      _ ≤ n := H.log_le_lem_187
  calc _ = 10 * Real.log sc.T * (Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
        (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) + C * sc.T ^ (-(49 / 50 : ℝ)) + 1)) := by ring
    _ ≤ 10 * Real.log sc.T * ((sqrtDef C₀ C + C + 1) * n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_left h_step_7688 (by linarith)
    _ = (10 * (sqrtDef C₀ C + C + 1) * Real.log sc.T) * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) := by ring
    _ ≤ n * (n * Real.sqrt ((κ : ℝ) * N * (n + 1))) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg (by linarith) h_step_33655)
    _ = (n : ℝ) ^ 2 * Real.sqrt ((κ : ℝ) * N * (n + 1)) := by ring

theorem aux_sym_6813 : Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T ≤ sc.T ^ (-(4 / 5 : ℝ)) := by
  have hT := H.aux_le_lem_5472
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hC := H.hC
  have hN : (N : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith [H.aux_le_lem_6555, H.aux_le_lem_7922]
  have hsN : Real.sqrt N ≤ sc.T ^ (1 / 200 : ℝ) := by
    calc Real.sqrt N ≤ Real.sqrt (sc.T ^ (1 / 100 : ℝ)) := Real.sqrt_le_sqrt hN
      _ = sc.T ^ (1 / 200 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have e1 : sc.T ^ (1 / 200 : ℝ) * sc.T ^ (-(49 / 50 : ℝ)) = sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have e2 : 1 / sc.T ≤ sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have aux_sym_7858 : sc.T ^ (-(4 / 5 : ℝ)) = sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have aux_sym_9197 : C + 1 ≤ sc.T ^ (7 / 40 : ℝ) :=
    H.hxC.trans (Real.rpow_le_rpow (by linarith [H.aux_le_lem_8021]) H.aux_le_lem_3821 (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(39 / 40 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  have hq : 0 ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
  calc Real.sqrt N * (C * sc.T ^ (-(49 / 50 : ℝ))) + 1 / sc.T
      ≤ sc.T ^ (1 / 200 : ℝ) * (C * sc.T ^ (-(49 / 50 : ℝ))) + sc.T ^ (-(39 / 40 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_right hsN (mul_nonneg hC.le hq)) e2
    _ = (C + 1) * sc.T ^ (-(39 / 40 : ℝ)) := by rw [← e1]; ring
    _ ≤ sc.T ^ (7 / 40 : ℝ) * sc.T ^ (-(39 / 40 : ℝ)) := mul_le_mul_of_nonneg_right aux_sym_9197 hp
    _ = sc.T ^ (-(4 / 5 : ℝ)) := aux_sym_7858.symm

theorem aux_lem_491 : Real.sqrt N * (Real.sqrt ((κ : ℝ) * (n + 1) * n * (Real.log ε⁻¹ + 2)) +
    (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9)) ≤
    Real.sqrt (auxDef_13041 C₀ C aux_sym_10149 * ((κ : ℝ) * N * (n + 1)) * n * Real.log n) := by
  refine H.aux_lem_14459.trans ?_
  have hC := H.hC
  have h2 : 0 ≤ sqrtDef C₀ C := by unfold sqrtDef; have := Real.sqrt_nonneg (2 * C₀ + 10); linarith
  have h_step_17229 : 0 ≤ Real.log n := by linarith [H.log_le_lem_696]
  have h_step_54353 : 0 ≤ (κ : ℝ) * N * (n + 1) * n * Real.log n := mul_nonneg (by positivity) h_step_17229
  have h3 : 0 < auxDef_3527 C₀ aux_sym_10149 := by unfold auxDef_3527; have := abs_nonneg aux_sym_10149; linarith [H.hC₀]
  have hc : sqrtDef C₀ C ^ 2 ≤ auxDef_13041 C₀ C aux_sym_10149 := by
    unfold auxDef_13041; have := mul_pos hC h3; linarith
  calc sqrtDef C₀ C * Real.sqrt ((κ : ℝ) * N * (n + 1) * n * Real.log n)
      = Real.sqrt (sqrtDef C₀ C ^ 2 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2]
    _ ≤ Real.sqrt (auxDef_13041 C₀ C aux_sym_10149 * ((κ : ℝ) * N * (n + 1) * n * Real.log n)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hc h_step_54353)
    _ = _ := by congr 1; ring

theorem aux_sym_4953 : (C * n ^ 3 * Real.sqrt (ε * κ) + C * aux_sym_7357.aux_decl_302 sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) ≤
    (n : ℝ) ^ (-C₀) := by
  have hk := H.aux_le_lem_10672
  have hn := H.aux_sym_1418
  have hC := H.hC
  have hε0 := H.aux_lt_lem
  have hr := H.aux_lt_lem_204
  have hr1 := H.aux_le_lem_5555
  have heq := H.aux_eq_lem_1858
  have aux_sym_10309 := H.aux_sym_10309
  obtain ⟨ρ, hρ⟩ : ∃ ρ, (n : ℝ) ^ (-C₀) = ρ := ⟨_, rfl⟩
  rw [hρ] at heq hr hr1 ⊢
  have hM : 0 < Real.sqrt ((κ : ℝ) * (n + 1)) := Real.sqrt_pos.mpr (by positivity)
  have h_step_12081 : (κ : ℝ) ≤ κ * (n + 1) := le_mul_of_one_le_right (Nat.cast_nonneg κ) (by linarith)
  have a1 : Real.sqrt (ε * κ) ≤ Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1)) := by
    rw [← Real.sqrt_mul hε0.le]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h_step_12081 hε0.le)
  have a2 : ε⁻¹ ≤ Real.sqrt ((κ : ℝ) * (n + 1)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    linarith [H.aux_le_lem_1797]
  have h_step_29335 : (0 : ℝ) < (n : ℝ) ^ 4 := pow_pos H.aux_sym_974 4
  have h_step_11817 : Real.sqrt ε = ρ / (n : ℝ) ^ 4 := by
    rw [heq, Real.sqrt_sq (div_nonneg hr.le h_step_29335.le)]
  have c0 : C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4) ≤ ρ / 2 := by
    rw [mul_div_assoc', div_le_div_iff₀ h_step_29335 (by norm_num)]
    have : (2 * C) * ((n : ℝ) ^ 3 * ρ) ≤ n * ((n : ℝ) ^ 3 * ρ) :=
      mul_le_mul_of_nonneg_right aux_sym_10309 (mul_pos (pow_pos H.aux_sym_974 3) hr).le
    nlinarith
  have h_step_41184 : (n : ℝ) ≤ ((n : ℝ) ^ 4) ^ 2 := by
    rw [← pow_mul]; exact le_self_pow₀ hn (by norm_num)
  have c1 : C * ε ≤ ρ / 2 := by
    rw [heq, div_pow, mul_div_assoc', div_le_div_iff₀ (pow_pos h_step_29335 2) (by norm_num)]
    have p1 : ρ ^ 2 ≤ ρ := by nlinarith
    have p2 : C * ρ ^ 2 * 2 ≤ 2 * C * ρ := by nlinarith
    have aux_sym_838 : 2 * C * ρ ≤ n * ρ := mul_le_mul_of_nonneg_right aux_sym_10309 hr.le
    have aux_sym_2364 : (n : ℝ) * ρ ≤ ((n : ℝ) ^ 4) ^ 2 * ρ := mul_le_mul_of_nonneg_right h_step_41184 hr.le
    linarith
  have aux_sym_8407 : C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * (n : ℝ) ^ 3 * Real.sqrt (ε * κ) ≤ C * (n : ℝ) ^ 3 * (Real.sqrt ε * Real.sqrt ((κ : ℝ) * (n + 1))) :=
          mul_le_mul_of_nonneg_left a1 (mul_nonneg hC.le (by positivity))
      _ = (C * (n : ℝ) ^ 3 * (ρ / (n : ℝ) ^ 4)) * Real.sqrt ((κ : ℝ) * (n + 1)) := by rw [h_step_11817]; ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c0 hM.le
  have d1 : 1 ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε0.ne').symm
      _ ≤ ε * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_left a2 hε0.le
  have aux_sym_6691 : C * aux_sym_7357.aux_decl_302 sc 9 ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) :=
    calc C * aux_sym_7357.aux_decl_302 sc 9 ≤ C * 1 := mul_le_mul_of_nonneg_left H.aux_le_lem_9782 hC.le
      _ ≤ C * (ε * Real.sqrt ((κ : ℝ) * (n + 1))) := mul_le_mul_of_nonneg_left d1 hC.le
      _ = (C * ε) * Real.sqrt ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ ρ / 2 * Real.sqrt ((κ : ℝ) * (n + 1)) := mul_le_mul_of_nonneg_right c1 hM.le
  rw [div_le_iff₀ hM]
  linarith

end aux_sym_10207.Base.AuxNs569.AuxNs2514
