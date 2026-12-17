module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs4287.LogNs19

theorem aux_sym_9480 (c₂ : ℕ) {S z k N T β t : ℝ} (hS : 100 ≤ S) (h_step_18726 : 0 ≤ z) (h_step_3067 : z ≤ S) (aux_sym_6640 : 1 ≤ k)
    (h_step_16911 : k ≤ S) (hN : S ^ 20 ≤ N) (h_step_38920 : N ^ 10 ≤ T) (hT : S ^ 30 ≤ T) (hβ : T ^ 30 ≤ β) (aux_sym_9449 : 0 ≤ t)
    (ht : t ≤ 2 * z * β) :
    N * (k * (β / (2 * T))) + N * ((S ^ 7)⁻¹ * (10 * t * √(k * z))) +
        (√N * (√(k * (z + 1)) + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * √(k * z)) +
        (√N * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * √(k * N * z)) ≤ k * N * β / S ^ 4 ∧
      N * (β * S ^ c₂) + N * 2000 * (N * (S ^ c₂ + 2)) *
          Real.log (2 * (N * (S ^ c₂ + 2)) / (N ^ 2 * S ^ 10)⁻¹) ≤
        2 * (k * N) * β * S ^ (2 * c₂ + 13) := by
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have h_step_50788 : S ≠ 0 := hS0.ne'
  have h_step_14798 : S ≤ S ^ 20 := le_self_pow₀ hS1 (by norm_num)
  have aux_sym_6804 : 0 < N := by linarith
  have h_step_2910 : N ≠ 0 := aux_sym_6804.ne'
  have h_step_34351 : 100 ≤ N := by linarith
  have aux_sym_9572 : 1 ≤ T := by linarith [one_le_pow₀ (n := 30) hS1]
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_23329 : T ≤ T ^ 30 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_45916 : 0 < β := by linarith
  have h_step_35014 : N ^ 10 ≤ β := by linarith
  have h_step_10886 : 16 ≤ S ^ 10 := by linarith [le_self_pow₀ (n := 10) hS1 (by norm_num)]
  refine ⟨?_, ?_⟩
  · have h_step_6488 : √(k * N * z) = √N * √(k * z) := by
      rw [show k * N * z = N * (k * z) by ring, Real.sqrt_mul aux_sym_6804.le]
    rw [h_step_6488]
    have h_step_35662 : S ^ 10 ≤ √N := by
      have h := Real.sqrt_le_sqrt (show (S ^ 10) ^ 2 ≤ N by rw [← pow_mul]; exact hN)
      rwa [Real.sqrt_sq (by positivity)] at h
    have h_step_37299 : √N ^ 2 = N := Real.sq_sqrt aux_sym_6804.le
    have h_step_33695 : √(k * z) ≤ S := by
      have h := Real.sqrt_le_sqrt (show k * z ≤ S * S from mul_le_mul h_step_16911 h_step_3067 h_step_18726 hS0.le)
      rwa [Real.sqrt_mul_self hS0.le] at h
    have h_step_6977 : √(k * (z + 1)) ≤ 2 * S := by
      have h := Real.sqrt_le_sqrt (show k * (z + 1) ≤ (2 * S) ^ 2 by
        have h1 := mul_le_mul h_step_16911 (show z + 1 ≤ S + 1 by linarith) (by linarith) hS0.le
        have h2 := mul_le_mul_of_nonneg_left hS1 hS0.le
        linarith)
      rwa [Real.sqrt_sq (by positivity)] at h
    set aux_sym_1581 := √N with hsN
    set sk := √(k * z) with hsk
    set h_step_49935 := √(k * (z + 1)) with h_step_8650
    have h_step_53975 : 0 ≤ sk := Real.sqrt_nonneg _
    have h_step_27000 : 0 ≤ h_step_49935 := Real.sqrt_nonneg _
    have h_step_29068 : 1 ≤ aux_sym_1581 := le_trans (one_le_pow₀ hS1) h_step_35662
    have htS : t ≤ 2 * S * β := by
      have := mul_le_mul_of_nonneg_right h_step_3067 h_step_45916.le
      linarith
    have h_step_487 : t * sk ≤ 2 * S ^ 2 * β := by
      have := mul_le_mul htS h_step_33695 h_step_53975 (by positivity)
      linarith
    have h_step_22640 : 0 ≤ 10 * t * sk := by positivity
    have hρ : 10 * t * sk ≤ 20 * S ^ 2 * β := by linarith
    set X := k * N * β / (5 * S ^ 4) with hX
    have h_step_54353 : 0 ≤ X := by positivity
    have h_step_28605 : (S ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hS1)
    have h_step_9807 : 0 ≤ (S ^ 7)⁻¹ := by positivity
    have h_step_2030 : ∀ c : ℝ, c ≤ 20 → c * N * β / S ^ 5 ≤ X := by
      intro c hc
      rw [hX, div_le_div_iff₀ (by positivity) (by positivity)]
      have h_step_40367 : 100 ≤ k * S := by
        have := mul_le_mul_of_nonneg_right aux_sym_6640 hS0.le
        linarith
      have h_step_11470 : 0 ≤ N * β * S ^ 4 := by positivity
      have ha := mul_le_mul_of_nonneg_left h_step_40367 h_step_11470
      have hb := mul_le_mul_of_nonneg_left hc h_step_11470
      have e : N * β * S ^ 4 * (k * S) = k * N * β * S ^ 5 := by ring
      linarith
    have h1 : N * (k * (β / (2 * T))) ≤ X := by
      rw [show N * (k * (β / (2 * T))) = k * N * β / (2 * T) by ring]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      have h_step_27729 : 100 ≤ S ^ 26 := by linarith [le_self_pow₀ (n := 26) hS1 (by norm_num)]
      have h_step_38790 : S ^ 30 = S ^ 4 * S ^ 26 := by ring
      have := mul_le_mul_of_nonneg_left h_step_27729 (by positivity : (0 : ℝ) ≤ S ^ 4)
      linarith
    have h2 : N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ X := by
      calc N * ((S ^ 7)⁻¹ * (10 * t * sk)) ≤ N * ((S ^ 7)⁻¹ * (20 * S ^ 2 * β)) := by gcongr
        _ = 20 * N * β / S ^ 5 := by field_simp; try ring
        _ ≤ X := h_step_2030 20 (by norm_num)
    have h3 : (aux_sym_1581 * (h_step_49935 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk) ≤ X := by
      have h_step_17156 : 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ = 16 / S ^ 10 by field_simp,
          div_le_one (by positivity)]
        exact h_step_10886
      have hc : aux_sym_1581 * (h_step_49935 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹ ≤ 4 * S * aux_sym_1581 := by
        have ha : aux_sym_1581 * (h_step_49935 + (S ^ 7)⁻¹) ≤ aux_sym_1581 * (2 * S + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h_step_9841 : aux_sym_1581 ≤ S * aux_sym_1581 := le_mul_of_one_le_left (by linarith) hS1
        linarith
      have h_step_19554 : 400 * S ^ 7 ≤ k * aux_sym_1581 := by
        have aux_sym_6639 : 400 ≤ S ^ 3 := by
          have := pow_le_pow_left₀ (by norm_num) hS 3
          norm_num at this
          linarith
        have e : S ^ 10 = S ^ 3 * S ^ 7 := by ring
        have h1 := mul_le_mul_of_nonneg_right aux_sym_6639 (by positivity : (0 : ℝ) ≤ S ^ 7)
        have h2 := mul_le_mul_of_nonneg_right aux_sym_6640 (by linarith : (0 : ℝ) ≤ aux_sym_1581)
        linarith
      calc (aux_sym_1581 * (h_step_49935 + (S ^ 7)⁻¹) + 16 * N ^ 2 * (N ^ 2 * S ^ 10)⁻¹) * (10 * t * sk)
          ≤ (4 * S * aux_sym_1581) * (20 * S ^ 2 * β) := mul_le_mul hc hρ h_step_22640 (by positivity)
        _ ≤ X := by
          rw [hX, le_div_iff₀ (by positivity), ← h_step_37299]
          have hb : 0 ≤ aux_sym_1581 * β := by positivity
          have := mul_le_mul_of_nonneg_right h_step_19554 hb
          linarith
    have h4 : (aux_sym_1581 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (aux_sym_1581 * sk)) ≤ X := by
      have hA : 1 ≤ aux_sym_1581 * (S ^ 7)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        have : S ^ 7 ≤ S ^ 10 := pow_le_pow_right₀ hS1 (by norm_num)
        linarith
      have hB : 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 1 := by
        rw [show 4 * N * (N ^ 2 * S ^ 10)⁻¹ = 4 / (N * S ^ 10) by field_simp; try ring,
          div_le_one (by positivity)]
        have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ N by linarith)
          (by positivity : (0 : ℝ) ≤ S ^ 10)
        linarith
      have hc : aux_sym_1581 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹ ≤ 2 * (aux_sym_1581 * (S ^ 7)⁻¹) := by linarith
      have hd : t * (aux_sym_1581 * sk) ≤ aux_sym_1581 * (2 * S ^ 2 * β) := by
        rw [show t * (aux_sym_1581 * sk) = aux_sym_1581 * (t * sk) by ring]
        exact mul_le_mul_of_nonneg_left h_step_487 (by linarith)
      calc (aux_sym_1581 * (S ^ 7)⁻¹ + 4 * N * (N ^ 2 * S ^ 10)⁻¹) * (t * (aux_sym_1581 * sk))
          ≤ (2 * (aux_sym_1581 * (S ^ 7)⁻¹)) * (aux_sym_1581 * (2 * S ^ 2 * β)) :=
            mul_le_mul hc hd (by positivity) (by positivity)
        _ = 4 * N * β / S ^ 5 := by rw [← h_step_37299]; field_simp; try ring
        _ ≤ X := h_step_2030 4 (by norm_num)
    have aux_sym_6595 : k * N * β / S ^ 4 = 5 * X := by rw [hX]; field_simp; try ring
    rw [aux_sym_6595]
    linarith
  · set y := S ^ c₂ with hy
    have hy1 : 1 ≤ y := one_le_pow₀ hS1
    have aux_sym_5406 : S ^ (2 * c₂ + 13) = y ^ 2 * S ^ 13 := by rw [hy]; ring
    have hx : 2 * (N * (y + 2)) / (N ^ 2 * S ^ 10)⁻¹ = 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      rw [div_inv_eq_mul]; ring
    rw [hx, aux_sym_5406]
    have aux_sym_5417 : Real.log (2 * N ^ 3 * (y + 2) * S ^ 10) ≤ 2 * N ^ 3 * (y + 2) * S ^ 10 := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * N ^ 3 * (y + 2) * S ^ 10)
      linarith
    have aux_sym_4271 : 36000 ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) h_step_34351 3
      norm_num at this
      linarith
    have aux_sym_8366 : N ^ 7 ≤ N ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h_step_54048 : 36000 * N ^ 4 ≤ β := by
      have : 36000 * N ^ 4 ≤ N ^ 3 * N ^ 4 :=
        mul_le_mul_of_nonneg_right aux_sym_4271 (by positivity)
      have e : N ^ 3 * N ^ 4 = N ^ 7 := by ring
      linarith
    have hyy' : y ≤ y ^ 2 := by
      have := mul_le_mul_of_nonneg_left hy1 (by linarith : (0 : ℝ) ≤ y)
      nlinarith
    have h_step_17688 : (y + 2) ^ 2 ≤ 9 * y ^ 2 := by nlinarith
    have h_step_32488 : 1 ≤ S ^ 13 := one_le_pow₀ hS1
    have h_step_12079 : y ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 ≤ y ^ 2 * S ^ 13 := le_mul_of_one_le_right (by positivity) h_step_32488
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) aux_sym_6640
      linarith [hyy']
    have aux_sym_969 : y ^ 2 * S ^ 10 ≤ k * (y ^ 2 * S ^ 13) := by
      have b : y ^ 2 * S ^ 10 ≤ y ^ 2 * S ^ 13 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) (by positivity)
      have c : y ^ 2 * S ^ 13 ≤ k * (y ^ 2 * S ^ 13) := le_mul_of_one_le_left (by positivity) aux_sym_6640
      linarith
    have h_step_11470 : 0 ≤ N * β := by positivity
    calc N * (β * y) + N * 2000 * (N * (y + 2)) * Real.log (2 * N ^ 3 * (y + 2) * S ^ 10)
        ≤ N * (β * y) + N * 2000 * (N * (y + 2)) * (2 * N ^ 3 * (y + 2) * S ^ 10) := by
          gcongr
      _ = N * β * y + 4000 * N ^ 5 * (y + 2) ^ 2 * S ^ 10 := by ring
      _ ≤ N * β * y + 36000 * N ^ 4 * (N * y ^ 2 * S ^ 10) := by
          have := mul_le_mul_of_nonneg_left h_step_17688 (by positivity : (0 : ℝ) ≤ 4000 * N ^ 5 * S ^ 10)
          linarith
      _ ≤ N * β * y + β * (N * y ^ 2 * S ^ 10) := by gcongr
      _ ≤ 2 * (k * N) * β * (y ^ 2 * S ^ 13) := by
          have h1 := mul_le_mul_of_nonneg_left h_step_12079 h_step_11470
          have h2 := mul_le_mul_of_nonneg_left aux_sym_969 h_step_11470
          linarith

end aux_sym_10207.AuxNs4287.LogNs19
