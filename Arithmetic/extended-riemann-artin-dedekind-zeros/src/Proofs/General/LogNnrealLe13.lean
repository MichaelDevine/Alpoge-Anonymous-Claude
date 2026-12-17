module

public import Mathlib

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028

theorem log_le_lem_611 {h n r eA e' H M₀ N₃ W aux_sym_9497 aux_sym_7879 E₁ D ε₁ C₂ Θ : ℝ}
    (hh : 1 ≤ h) (hn : 2 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hE : 0 ≤ E₁) (hN₃ : 1 ≤ N₃) (h_step_7816 : 1 ≤ M₀) (hH : 1 ≤ H)
    (hC : 0 ≤ C₂) (aux_sym_7719 : eA - n ≤ e') (h_step_22727 : e' ≤ eA) (he0 : 0 ≤ e') (hε : 0 ≤ ε₁)
    (h_step_15580 : ε₁ * n * (eA * Real.log 2) ^ 2 ≤ n ^ 2)
    (hD : D ≤ h * W * (eA * Real.log 2) + h * M₀ * E₁) (hW : H * W ≤ aux_sym_9497 + r * M₀) (h_step_40497 : r * eA ≤ H)
    (h_step_46192 : 0 ≤ aux_sym_9497) (hWr : aux_sym_9497 ≤ r * (H * M₀)) (h_step_40416 : aux_sym_7879 ≤ e' * aux_sym_9497)
    (hΘ : 100 ≤ Θ) (h_step_22431 : D ≤ h * Θ) (h_step_5682 : H ≤ Θ) (h_step_45788 : M₀ ≤ Θ) (h_step_5841 : N₃ ≤ Θ ^ 301) (h_step_4250 : n ≤ Θ)
    (h_step_36125 : C₂ ≤ Θ) :
    N₃ * (H * (D + h) - h * (e' * aux_sym_9497 - aux_sym_7879) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤
        N₃ * (h * aux_sym_7879 * Real.log 2 + h * (H * M₀) * (E₁ + (3 + 2 * C₂) * n ^ 2)) ∧
      N₃ * (H * (D + h) - h * (e' * aux_sym_9497 - aux_sym_7879) * Real.log 2) +
          C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * Real.log 2) ^ 2) ≤ h * Θ ^ 350 := by
  have h_step_14704 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have aux_sym_9303 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set L2 := Real.log 2 with hL2
  have h_step_8519 : 0 ≤ H := by linarith
  have aux_sym_6804 : 0 ≤ N₃ := by linarith
  have aux_sym_7333 : 0 ≤ M₀ := by linarith
  have aux_sym_8602 : 0 ≤ h := by linarith
  have aux_sym_1930 : 0 ≤ n := by linarith
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_36657 : 1 ≤ Θ := by linarith
  have h_step_39651 : 0 ≤ eA := le_trans he0 h_step_22727
  have h_step_30116 : 0 ≤ H * M₀ := mul_nonneg h_step_8519 aux_sym_7333
  have h_step_946 : 0 ≤ h * L2 := mul_nonneg aux_sym_8602 h_step_14704.le
  have hn2 : 4 ≤ n ^ 2 := by nlinarith only [hn]
  have hq : ε₁ * n * (e' * L2) ^ 2 ≤ n ^ 2 := by
    have h1 : (e' * L2) ^ 2 ≤ (eA * L2) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg he0 h_step_14704.le) (mul_le_mul_of_nonneg_right h_step_22727 h_step_14704.le) 2
    exact le_trans (mul_le_mul_of_nonneg_left h1 (mul_nonneg hε aux_sym_1930)) h_step_15580
  have aux_sym_9176 : 0 ≤ C₂ * h * (H * M₀) * N₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg hC aux_sym_8602) h_step_30116) aux_sym_6804
  have f1 : C₂ * h * (H * M₀) * N₃ * (n ^ 2 + ε₁ * n * (e' * L2) ^ 2) ≤
      C₂ * h * (H * M₀) * N₃ * (2 * n ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hq]) aux_sym_9176
  have a1 := mul_le_mul_of_nonneg_left hD h_step_8519
  have aux_sym_8407 := mul_le_mul_of_nonneg_left hW (mul_nonneg (mul_nonneg aux_sym_8602 h_step_39651) h_step_14704.le)
  have c1 : aux_sym_9497 * (eA - e') ≤ aux_sym_9497 * n := mul_le_mul_of_nonneg_left (by linarith) h_step_46192
  have c2 : aux_sym_9497 ≤ n * (H * M₀) := hWr.trans (mul_le_mul_of_nonneg_right hrn h_step_30116)
  have aux_sym_10146 : aux_sym_9497 * n ≤ n * (H * M₀) * n := mul_le_mul_of_nonneg_right c2 aux_sym_1930
  have aux_sym_10046 := mul_le_mul_of_nonneg_left (c1.trans aux_sym_10146) h_step_946
  have d1 := mul_le_mul_of_nonneg_left h_step_40497 (mul_nonneg h_step_946 aux_sym_7333)
  have h_step_54353 : 0 ≤ h * (H * M₀) * n ^ 2 := mul_nonneg (mul_nonneg aux_sym_8602 h_step_30116) (sq_nonneg n)
  have e1 := mul_le_mul_of_nonneg_right aux_sym_9303.le h_step_54353
  have e2 := mul_le_mul_of_nonneg_right (aux_sym_9303.le.trans (by linarith : (1 : ℝ) ≤ n ^ 2))
    (mul_nonneg aux_sym_8602 h_step_30116)
  have h_step_28705 : 1 ≤ M₀ * n ^ 2 := by nlinarith only [h_step_7816, hn2]
  have aux_sym_7858 := mul_le_mul_of_nonneg_left h_step_28705 (mul_nonneg h_step_8519 aux_sym_8602)
  have hX : H * (D + h) - h * (e' * aux_sym_9497 - aux_sym_7879) * L2 - h * aux_sym_7879 * L2 ≤
      h * (H * M₀) * E₁ + 3 * (h * (H * M₀) * n ^ 2) := by
    linarith only [a1, aux_sym_8407, aux_sym_10046, d1, e1, e2, aux_sym_7858]
  have hX' := mul_le_mul_of_nonneg_left hX aux_sym_6804
  refine ⟨by linarith only [hX', f1], ?_⟩
  have g1 : 0 ≤ h * (e' * aux_sym_9497 - aux_sym_7879) * L2 :=
    mul_nonneg (mul_nonneg aux_sym_8602 (by linarith)) h_step_14704.le
  have h_step_39731 : h ≤ h * Θ := le_mul_of_one_le_right aux_sym_8602 h_step_36657
  have h_step_39816 : D + h ≤ 2 * h * Θ := by linarith only [h_step_22431, h_step_39731]
  have h_step_12290 : 0 ≤ 2 * h * Θ := mul_nonneg (by linarith) h_step_23845
  have p1 : H * (D + h) ≤ Θ * (2 * h * Θ) :=
    (mul_le_mul_of_nonneg_left h_step_39816 h_step_8519).trans (mul_le_mul_of_nonneg_right h_step_5682 h_step_12290)
  have p2 : N₃ * (H * (D + h) - h * (e' * aux_sym_9497 - aux_sym_7879) * L2) ≤ N₃ * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [p1, g1]) aux_sym_6804
  have aux_sym_838 : N₃ * (Θ * (2 * h * Θ)) ≤ Θ ^ 301 * (Θ * (2 * h * Θ)) :=
    mul_le_mul_of_nonneg_right h_step_5841 (mul_nonneg h_step_23845 h_step_12290)
  have aux_sym_1323 : C₂ * H ≤ Θ * Θ := mul_le_mul h_step_36125 h_step_5682 h_step_8519 h_step_23845
  have aux_sym_1492 : C₂ * H * M₀ ≤ Θ * Θ * Θ := mul_le_mul aux_sym_1323 h_step_45788 aux_sym_7333 (mul_nonneg h_step_23845 h_step_23845)
  have aux_sym_4257 : C₂ * H * M₀ * N₃ ≤ Θ * Θ * Θ * Θ ^ 301 :=
    mul_le_mul aux_sym_1492 h_step_5841 aux_sym_6804 (mul_nonneg (mul_nonneg h_step_23845 h_step_23845) h_step_23845)
  have aux_sym_9620 : n ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ aux_sym_1930 h_step_4250 2
  have aux_sym_4065 : C₂ * H * M₀ * N₃ * n ^ 2 ≤ Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 :=
    mul_le_mul aux_sym_4257 aux_sym_9620 (sq_nonneg n) (by positivity)
  have aux_sym_3922 := mul_le_mul_of_nonneg_left aux_sym_4065 (by linarith : (0 : ℝ) ≤ 2 * h)
  have r1 : Θ ^ 303 ≤ Θ ^ 306 := pow_le_pow_right₀ h_step_36657 (by norm_num)
  have h_step_2610 := mul_le_mul_of_nonneg_left r1 aux_sym_8602
  have r2 : (4 : ℝ) ≤ Θ ^ 44 := le_trans (by linarith) (le_self_pow₀ h_step_36657 (by norm_num))
  have aux_sym_1252 : Θ ^ 350 = Θ ^ 306 * Θ ^ 44 := by ring
  have aux_sym_8663 := mul_le_mul_of_nonneg_left r2 (mul_nonneg aux_sym_8602 (pow_nonneg h_step_23845 306))
  have s1 : Θ ^ 301 * (Θ * (2 * h * Θ)) = 2 * (h * Θ ^ 303) := by ring
  have s2 : Θ * Θ * Θ * Θ ^ 301 * Θ ^ 2 = Θ ^ 306 := by ring
  rw [s2] at aux_sym_3922
  rw [s1] at aux_sym_838
  rw [aux_sym_1252]
  linarith only [p2, aux_sym_838, f1, aux_sym_3922, h_step_2610, aux_sym_8663]

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5028
