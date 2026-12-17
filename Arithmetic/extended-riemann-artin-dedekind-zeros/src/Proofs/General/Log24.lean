module
public import Proofs.Finset.LogSqrtFinset2

@[expose] public section

noncomputable section

namespace aux_sym_10207.Base.AuxNs569.AuxNs2514

open aux_sym_9833 aux_sym_10207

variable {C₀ C aux_sym_10149 ϑ B : ℝ} {K ce : ℕ} {x : ℝ} {sc : AuxStruct286} {h ε Θ : ℝ} {n κ aux_sym_7106 N : ℕ}
  (H : AuxNs2514 C₀ C aux_sym_10149 ϑ B K ce x sc h ε Θ n κ aux_sym_7106 N)
include H

theorem aux_lem_11044 : AuxNs207.AuxStruct74 (h * sc.T ^ 2) sc.T 1 := by
  have hT := H.aux_le_lem_5472
  have h_step_5649 := H.aux_le_lem_7893
  have hh := H.aux_le_lem_4314
  have hc := (aux_le_lem_1447 C₀ K).1
  have aux_sym_2979 : sc.T ^ 6 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.fld_2143
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have aux_sym_10464 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hh
  refine ⟨by linarith, h_step_5649, by linarith, ?_, ?_, le_rfl, ⟨sc.ω, ?_⟩⟩
  · calc sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_right aux_sym_2979 (by positivity)
  · rw [div_le_one (by linarith)]; exact hT
  · have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh hT
    have hle : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 :=
      calc h * sc.T ^ 2 = 1 * (h * sc.T ^ 2) := by ring
        _ ≤ h * (h * sc.T ^ 2) := mul_le_mul_of_nonneg_right hh (mul_nonneg (by linarith) (sq_nonneg _))
        _ = (h * sc.T) ^ 2 := by ring
    calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 := pow_le_pow_left₀ (by linarith) hle 140
      _ = (h * sc.T) ^ 280 := by ring
      _ ≤ (h * sc.T) ^ auxDef_12214 C₀ K := pow_le_pow_right₀ h_step_36435 (by omega)
      _ ≤ sc.ω.Λ := H.hS.fld_1990

theorem aux_le_lem_1548 {m : ℕ} (hm : m ≤ auxDef_12214 C₀ K) : Θ ^ m ≤ sc.T :=
  (pow_le_pow_right₀ H.aux_le_lem_3351 hm).trans H.aux_sym_7601

theorem aux_sym_11018 : Θ ^ K ≤ sc.T := H.aux_le_lem_1548 (by have := (aux_le_lem_1447 C₀ K).2; omega)

theorem aux_le_lem_4029 : (N : ℝ) ≤ sc.T := H.aux_sym_4271.trans (H.aux_le_lem_1548 (by have := (aux_le_lem_1447 C₀ K).2; omega))

theorem aux_le_lem_10412 : Θ ^ (2 * K + aux_sym_10904 C₀ + 5) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.aux_le_lem_3351
  have h0 : 0 ≤ Θ ^ (2 * K + aux_sym_10904 C₀ + 5) := by positivity
  have h1 : (Θ ^ (2 * K + aux_sym_10904 C₀ + 5)) ^ 100 ≤ sc.T := by
    rw [← pow_mul, mul_comm]; exact H.aux_sym_7601
  calc Θ ^ (2 * K + aux_sym_10904 C₀ + 5) = ((Θ ^ (2 * K + aux_sym_10904 C₀ + 5)) ^ 100) ^ (((100 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
    _ ≤ sc.T ^ (((100 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = sc.T ^ (1 / 100 : ℝ) := by norm_num

theorem aux_le_lem_6555 : (N : ℝ) * 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hΘ := H.aux_le_lem_3351
  have h_step_8675 : 2 ≤ Θ := by linarith [H.aux_sym_3111, H.aux_sym_8098]
  calc (N : ℝ) * 2 ≤ Θ ^ (2 * K + 1) * Θ := mul_le_mul H.aux_sym_4271 h_step_8675 (by norm_num) (by positivity)
    _ = Θ ^ (2 * K + 2) := by ring
    _ ≤ Θ ^ (2 * K + aux_sym_10904 C₀ + 5) := pow_le_pow_right₀ hΘ (by omega)
    _ ≤ _ := H.aux_le_lem_10412

theorem aux_le_lem_7497 : (N : ℝ) * 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
  rw [mul_zero]; exact Real.rpow_nonneg (by linarith [H.aux_le_lem_5472]) _

theorem aux_le_lem_6124 (A : ℝ) : Θ ^ (-(max A 0)) ≤ x ^ (-A) := by
  have hx := H.aux_le_lem_8021
  rcases le_total 0 A with hA | hA
  · rw [max_eq_left hA]
    exact Real.rpow_le_rpow_of_nonpos (by linarith) H.aux_sym_8098 (by linarith)
  · rw [max_eq_right hA, neg_zero, Real.rpow_zero]
    exact Real.one_le_rpow hx (by linarith)

theorem aux_sym_10373 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log ((κ : ℝ) * n))) ≤
    h * sc.T ^ 2 / 10 ^ 9 := by
  have hn := H.aux_sym_1418
  have hh := H.aux_le_lem_4314
  have aux_sym_8602 : (0 : ℝ) ≤ h := by linarith
  have hk := H.aux_le_lem_10672
  have hC := H.hC
  have hΘ := H.aux_le_lem_3351
  have h3 : 0 < auxDef_3527 C₀ aux_sym_10149 := by unfold auxDef_3527; have := abs_nonneg aux_sym_10149; linarith [H.hC₀]
  have hP : 0 ≤ C * h * ((κ : ℝ) * (n + 1)) * n :=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le aux_sym_8602) (by positivity)) (by positivity)
  have s1 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (Real.log aux_sym_7106 + n + Real.log ((κ : ℝ) * n))) ≤
      (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (auxDef_3527 C₀ aux_sym_10149 * n * n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.log_le_lem_845.trans (mul_le_mul_of_nonneg_left H.log_le_lem_518 (mul_pos h3 H.aux_sym_974).le)) hP) (Nat.cast_nonneg N)
  have hpre : 0 ≤ C * auxDef_3527 C₀ aux_sym_10149 * h * N * (n : ℝ) ^ 3 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC.le h3.le) aux_sym_8602) (Nat.cast_nonneg N)) (by positivity)
  have hn1 : (n : ℝ) + 1 ≤ 2 * n := by linarith
  have s2 : (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (auxDef_3527 C₀ aux_sym_10149 * n * n)) ≤
      4 * C * auxDef_3527 C₀ aux_sym_10149 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by
    calc (N : ℝ) * (C * h * ((κ : ℝ) * (n + 1)) * n * (auxDef_3527 C₀ aux_sym_10149 * n * n))
        = C * auxDef_3527 C₀ aux_sym_10149 * h * N * (n : ℝ) ^ 3 * ((κ : ℝ) * (n + 1)) := by ring
      _ ≤ C * auxDef_3527 C₀ aux_sym_10149 * h * N * (n : ℝ) ^ 3 * ((2 * ε⁻¹ ^ 2) * (2 * n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul H.aux_le_lem_8097 hn1 (by positivity) (by positivity)) hpre
      _ = 4 * C * auxDef_3527 C₀ aux_sym_10149 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) := by ring
  have h_step_23960 : (n : ℝ) ^ aux_sym_10904 C₀ ≤ Θ ^ aux_sym_10904 C₀ :=
    pow_le_pow_left₀ (by positivity) (H.aux_le_lem_7180.trans H.aux_sym_8098) _
  have aux_sym_7098 : (N : ℝ) * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4) ≤ Θ ^ (2 * K + 1 + aux_sym_10904 C₀) := by
    rw [pow_add]
    exact mul_le_mul H.aux_sym_4271 (H.aux_le_lem_1787.trans h_step_23960) (by positivity) (by positivity)
  have hxK : 4 * C * auxDef_3527 C₀ aux_sym_10149 * 10 ^ 9 ≤ Θ := H.hxK.trans H.aux_sym_8098
  have aux_sym_9858 : Θ ^ (2 * K + 1 + aux_sym_10904 C₀) * Θ ≤ sc.T := by
    rw [← pow_succ]; exact H.aux_le_lem_1548 (by have := (aux_le_lem_1447 C₀ K).2; omega)
  have hT := H.aux_le_lem_5472
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hT
  have hq : 0 ≤ Θ ^ (2 * K + 1 + aux_sym_10904 C₀) := by positivity
  have hQ : 0 ≤ 4 * C * auxDef_3527 C₀ aux_sym_10149 * 10 ^ 9 :=
    (mul_pos (mul_pos (mul_pos (by norm_num) hC) h3) (by norm_num)).le
  have aux_sym_4813 : 4 * C * auxDef_3527 C₀ aux_sym_10149 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9 ≤ h * sc.T ^ 2 := by
    calc 4 * C * auxDef_3527 C₀ aux_sym_10149 * h * (N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * 10 ^ 9
        = h * ((N * (ε⁻¹ ^ 2 * (n : ℝ) ^ 4)) * (4 * C * auxDef_3527 C₀ aux_sym_10149 * 10 ^ 9)) := by ring
      _ ≤ h * (Θ ^ (2 * K + 1 + aux_sym_10904 C₀) * Θ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_7098 hxK hQ hq) aux_sym_8602
      _ ≤ h * sc.T ^ 2 := mul_le_mul_of_nonneg_left (aux_sym_9858.trans h_step_23329) aux_sym_8602
  rw [le_div_iff₀ (by norm_num)]
  exact (mul_le_mul_of_nonneg_right (s1.trans s2) (by norm_num)).trans aux_sym_4813

theorem log_le_lem_138 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ h := by
  have hT := H.aux_le_lem_5472
  have hh := H.aux_le_lem_4314
  have aux_sym_8602 : (0 : ℝ) ≤ h := by linarith
  have hc := (aux_le_lem_1447 C₀ K).1
  have h_step_13241 : sc.T ^ 28 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.fld_2143
  obtain ⟨s, hs0, h_step_6837⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = h :=
    ⟨h ^ ((4 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg aux_sym_8602 _, Real.rpow_inv_natCast_pow aux_sym_8602 (by norm_num)⟩
  have h_step_6786 : sc.T ^ 7 ≤ s := by
    have : (sc.T ^ 7) ^ 4 ≤ s ^ 4 := by rw [h_step_6837, ← pow_mul]; exact h_step_13241
    exact (pow_le_pow_iff_left₀ (pow_nonneg (by linarith) 7) hs0 (by norm_num)).mp this
  have aux_sym_10464 : sc.T ^ 2 ≤ h := (pow_le_pow_right₀ hT (by omega)).trans H.hS.fld_2143
  have hs1 : 1 ≤ s := (one_le_pow₀ hT).trans h_step_6786
  have aux_sym_5417 : Real.log (h * sc.T ^ 2) ≤ 8 * s := by
    have h1 : Real.log (h * sc.T ^ 2) ≤ Real.log (s ^ 8) := by
      apply Real.log_le_log (by positivity)
      calc h * sc.T ^ 2 ≤ h * h := mul_le_mul_of_nonneg_left aux_sym_10464 aux_sym_8602
        _ = s ^ 8 := by rw [← h_step_6837]; ring
    rw [Real.log_pow] at h1
    have h2 : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s)]
    push_cast at h1
    linarith
  have aux_sym_4786 : 0 ≤ sc.T ^ 5 := pow_nonneg (by linarith) 5
  have h_step_21241 : 8 * sc.T ^ 5 ≤ sc.T ^ 6 := by
    have := H.aux_le_lem_7893
    calc 8 * sc.T ^ 5 ≤ sc.T * sc.T ^ 5 := mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786
      _ = sc.T ^ 6 := by ring
  have h21 : sc.T ^ 6 ≤ s ^ 3 :=
    calc sc.T ^ 6 ≤ sc.T ^ 21 := pow_le_pow_right₀ hT (by norm_num)
      _ = (sc.T ^ 7) ^ 3 := by ring
      _ ≤ s ^ 3 := pow_le_pow_left₀ (pow_nonneg (by linarith) 7) h_step_6786 3
  calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (8 * s) := mul_le_mul_of_nonneg_left aux_sym_5417 aux_sym_4786
    _ = (8 * sc.T ^ 5) * s := by ring
    _ ≤ sc.T ^ 6 * s := mul_le_mul_of_nonneg_right h_step_21241 hs0
    _ ≤ s ^ 3 * s := mul_le_mul_of_nonneg_right h21 hs0
    _ = h := by rw [← h_step_6837]; ring

end aux_sym_10207.Base.AuxNs569.AuxNs2514
