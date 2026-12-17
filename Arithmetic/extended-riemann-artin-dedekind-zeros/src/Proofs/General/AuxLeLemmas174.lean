module
public import Proofs.General.ExpLogSqrtLe23

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs5531.AuxNs3152

theorem aux_le_lem_4722 {h N M L P C D aux_sym_8165 h_step_441 n T aux_sym_6360 : ℝ} (hP : 1 ≤ P) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 2 ≤ n)
    (hC : 1 ≤ C) (hh : 0 < h) (hD0 : 0 ≤ D) (hD : D ≤ h * M * aux_sym_8165) (h_step_8288 : 0 ≤ aux_sym_8165) (h_step_36092 : 0 ≤ h_step_441)
    (hL : M * (1200 * n + 1) * P ≤ 640000 * L) (hlg : 0 ≤ aux_sym_6360) (hT : T ^ 6 * aux_sym_6360 * 10 ^ 12 ≤ h) :
    N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_441 + 1) + h) + T ^ 6 * aux_sym_6360) +
        3 * T ^ 6 * aux_sym_6360 ≤ h * (N * L) * (10 ^ 12 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) := by
  have aux_sym_6804 : 0 ≤ N := by linarith
  have hP0 : 0 ≤ P := by linarith
  have aux_sym_7333 : 0 ≤ M := by linarith
  have hK0 : 0 ≤ 1200 * n + 1 := by linarith
  have aux_sym_9176 : 0 ≤ C := by linarith
  have aux_sym_1930 : 0 ≤ n := by linarith
  have h_step_17208 : 0 ≤ h * N * M * (1200 * n + 1) * P :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hh.le aux_sym_6804) aux_sym_7333) hK0) hP0
  have h1 : N * (P * ((1200 * n + 1) * D)) ≤ h * N * M * (1200 * n + 1) * P * aux_sym_8165 := by
    have h_step_52764 : 0 ≤ N * P * (1200 * n + 1) := mul_nonneg (mul_nonneg aux_sym_6804 hP0) hK0
    have := mul_le_mul_of_nonneg_left hD h_step_52764
    calc N * (P * ((1200 * n + 1) * D)) = N * P * (1200 * n + 1) * D := by ring
      _ ≤ N * P * (1200 * n + 1) * (h * M * aux_sym_8165) := this
      _ = h * N * M * (1200 * n + 1) * P * aux_sym_8165 := by ring
  have h_step_17673 : 1 ≤ M * (1200 * n + 1) := by nlinarith
  have h_step_51773 : 1 ≤ M * (1200 * n + 1) * P := by nlinarith
  have h3 : N * (P * h) ≤ h * N * M * (1200 * n + 1) * P := by
    have h_step_23159 : 0 ≤ N * P * h := mul_nonneg (mul_nonneg aux_sym_6804 hP0) hh.le
    have := mul_le_mul_of_nonneg_left h_step_17673 h_step_23159
    calc N * (P * h) = N * P * h * 1 := by ring
      _ ≤ N * P * h * (M * (1200 * n + 1)) := this
      _ = h * N * M * (1200 * n + 1) * P := by ring
  have aux_sym_2979 : 0 ≤ T ^ 6 * aux_sym_6360 := mul_nonneg (by positivity) hlg
  have h_step_16490 : T ^ 6 * aux_sym_6360 ≤ h / 10 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]; linarith
  have h_step_44493 : 0 ≤ h / 10 ^ 12 := div_nonneg hh.le (by norm_num)
  have h4 : N * (T ^ 6 * aux_sym_6360) + 3 * (T ^ 6 * aux_sym_6360) ≤ h * N * M * (1200 * n + 1) * P := by
    have h_step_45501 : N * h ≤ h * N * M * (1200 * n + 1) * P := by
      have := mul_le_mul_of_nonneg_left h_step_51773 (mul_nonneg aux_sym_6804 hh.le)
      calc N * h = N * h * 1 := by ring
        _ ≤ N * h * (M * (1200 * n + 1) * P) := this
        _ = h * N * M * (1200 * n + 1) * P := by ring
    have a1 : N * (T ^ 6 * aux_sym_6360) ≤ N * (h / 10 ^ 12) := mul_le_mul_of_nonneg_left h_step_16490 aux_sym_6804
    have a2 : h / 10 ^ 12 ≤ N * (h / 10 ^ 12) := le_mul_of_one_le_left h_step_44493 hN
    have a3 : N * (h / 10 ^ 12) = N * h / 10 ^ 12 := by ring
    have aux_sym_6438 : 0 ≤ N * h := mul_nonneg aux_sym_6804 hh.le
    linarith
  have hE : 0 ≤ aux_sym_8165 + n * h_step_441 + n := by nlinarith [mul_nonneg aux_sym_1930 h_step_36092]
  have hX : 0 ≤ h * N * (10 ^ 12 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) :=
    mul_nonneg (mul_nonneg hh.le aux_sym_6804) (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hE)
  have hR : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) ≤
      h * (N * L) * (10 ^ 12 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) := by
    have hL' := mul_le_mul_of_nonneg_left hL hX
    have e1 : h * N * M * (1200 * n + 1) * P * (1562500 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) * (M * (1200 * n + 1) * P) / 640000 := by ring
    have e2 : h * (N * L) * (10 ^ 12 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) =
        h * N * (10 ^ 12 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n)) * (640000 * L) / 640000 := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right hL' (by norm_num)
  have aux_sym_7472 : aux_sym_8165 + 1202 * n * C * (h_step_441 + 1) + 2 ≤ 1562500 * (C + 1) * (aux_sym_8165 + n * h_step_441 + n) := by
    nlinarith [mul_nonneg aux_sym_9176 h_step_8288, mul_nonneg (mul_nonneg aux_sym_1930 aux_sym_9176) h_step_36092, mul_nonneg aux_sym_1930 h_step_36092,
      mul_nonneg aux_sym_1930 aux_sym_9176]
  have hfin := mul_le_mul_of_nonneg_left aux_sym_7472 h_step_17208
  have aux_sym_7858 : N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_441 + 1))) =
      1202 * n * C * (h_step_441 + 1) * (h * N * M * (1200 * n + 1) * P) := by ring
  have aux_sym_755 : N * (P * ((1200 * n + 1) * D + C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_441 + 1) + h) +
      T ^ 6 * aux_sym_6360) + 3 * T ^ 6 * aux_sym_6360 = N * (P * ((1200 * n + 1) * D)) +
      N * (P * (C * h * (M * (1200 * n + 1)) * (1202 * n) * (h_step_441 + 1))) + N * (P * h) +
      (N * (T ^ 6 * aux_sym_6360) + 3 * (T ^ 6 * aux_sym_6360)) := by ring
  have aux_sym_6595 : h * N * M * (1200 * n + 1) * P * (aux_sym_8165 + 1202 * n * C * (h_step_441 + 1) + 2) =
      h * N * M * (1200 * n + 1) * P * aux_sym_8165 + 1202 * n * C * (h_step_441 + 1) * (h * N * M * (1200 * n + 1) * P) +
      h * N * M * (1200 * n + 1) * P + h * N * M * (1200 * n + 1) * P := by ring
  rw [aux_sym_755, aux_sym_7858]
  linarith

end aux_sym_10207.AuxNs200.AuxNs5531.AuxNs3152
