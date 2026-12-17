module

public import Proofs.Measure.MeasureLogSqrtDefs

@[expose] public section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs1127

theorem aux_le_lem_9016 {h N M n r r' ρ h_step_2797 C₁ C₃ E D h_step_29383 aux_sym_4396 aux_sym_3730 aux_sym_852 S eq eA e' ε L A K₁ : ℝ}
    (hh : 0 ≤ h) (hN : 1 ≤ N) (hM : 1 ≤ M) (hn : 1 ≤ n) (hr : 0 ≤ r) (hrn : r ≤ n) (hr' : 0 ≤ r')
    (hA : 0 ≤ A) (h_step_36417 : r' ≤ A * n) (hρ : ρ = r' + 2 * r) (h_step_34606 : 0 ≤ h_step_2797) (hC₁ : 0 ≤ C₁) (h_step_28926 : 0 ≤ C₃)
    (hE : 0 ≤ E) (h_step_14704 : 0 ≤ L) (aux_sym_9303 : L ≤ 1)
    (hD : D ≤ h * h_step_29383 * (eq * L) + h_step_2797 * h * M * (E + n ^ 2))
    (hS0 : 0 ≤ S) (hS : S ≤ r' + 1) (h_step_12641 : S * h_step_29383 = aux_sym_4396) (h_step_15942 : aux_sym_3730 + aux_sym_852 = aux_sym_4396)
    (h_step_10093 : 0 ≤ aux_sym_3730) (h_step_52881 : aux_sym_3730 ≤ M * (r' + 1) * r) (h_step_32566 : 0 ≤ aux_sym_852) (hWp : aux_sym_852 ≤ M * (r' + 1) * r)
    (he'0 : e' ≤ eq) (aux_sym_7719 : eq - e' ≤ 3 * r' + 2 * n) (h_step_21245 : eA ≤ eq) (h_step_39651 : eq - eA ≤ (h_step_2797 + 9) * n + 3 * r')
    (hK₁ : 0 ≤ K₁) (hε : ε * n * (e' * L) ^ 2 ≤ K₁ * n ^ 2) :
    N * (S * D + C₁ * h * (M * (r' + 1)) * ρ * (h_step_2797 * r + 1) + h - h * aux_sym_3730 * e' * L) +
        C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) + h ≤
      h * (N * aux_sym_852) * (eA * L) +
        ((6 * A + 11 + 2 * h_step_2797) + C₁ * (A + 2) * (h_step_2797 + 1) + 2 + C₃ * (1 + K₁)) * h * (M * (r' + 1) * N) *
          (E + n ^ 2) := by
  have aux_sym_7333 : 0 ≤ M := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have aux_sym_1930 : 0 ≤ n := by linarith
  have hr1 : 0 ≤ r' + 1 := by linarith
  have hF : 0 ≤ E + n ^ 2 := add_nonneg hE (sq_nonneg n)
  have h_step_27243 : n ^ 2 ≤ E + n ^ 2 := by linarith
  have hMr : 0 ≤ M * (r' + 1) := mul_nonneg aux_sym_7333 hr1
  have hB : 0 ≤ h * M * (r' + 1) := mul_nonneg (mul_nonneg hh aux_sym_7333) hr1
  have hP : 0 ≤ h * M * (r' + 1) * N := mul_nonneg hB aux_sym_6804
  have h1 : S * D ≤ h * (aux_sym_3730 + aux_sym_852) * (eq * L) + h_step_2797 * (h * M * (r' + 1) * (E + n ^ 2)) := by
    have hc : 0 ≤ h_step_2797 * h * M * (E + n ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg h_step_34606 hh) aux_sym_7333) hF
    calc S * D ≤ S * (h * h_step_29383 * (eq * L) + h_step_2797 * h * M * (E + n ^ 2)) :=
          mul_le_mul_of_nonneg_left hD hS0
      _ = h * (S * h_step_29383) * (eq * L) + S * (h_step_2797 * h * M * (E + n ^ 2)) := by ring
      _ ≤ h * (S * h_step_29383) * (eq * L) + (r' + 1) * (h_step_2797 * h * M * (E + n ^ 2)) :=
          by linarith [mul_le_mul_of_nonneg_right hS hc]
      _ = h * (aux_sym_3730 + aux_sym_852) * (eq * L) + h_step_2797 * (h * M * (r' + 1) * (E + n ^ 2)) := by
          rw [h_step_12641, ← h_step_15942]; ring
  have h2 : h * aux_sym_3730 * ((eq - e') * L) ≤ (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - e') * L ≤ (3 * A + 2) * n := by
      have : (eq - e') * L ≤ eq - e' := mul_le_of_le_one_right (by linarith) aux_sym_9303
      linarith
    have a2 : aux_sym_3730 ≤ M * (r' + 1) * n := h_step_52881.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * aux_sym_3730 * ((eq - e') * L) ≤ h * (M * (r' + 1) * n) * ((3 * A + 2) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) h_step_14704)
            (mul_nonneg hh (mul_nonneg hMr aux_sym_1930))
      _ = (3 * A + 2) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h3 : h * aux_sym_852 * ((eq - eA) * L) ≤ (h_step_2797 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : (eq - eA) * L ≤ (h_step_2797 + 9 + 3 * A) * n := by
      have : (eq - eA) * L ≤ eq - eA := mul_le_of_le_one_right (by linarith) aux_sym_9303
      linarith
    have a2 : aux_sym_852 ≤ M * (r' + 1) * n := hWp.trans (mul_le_mul_of_nonneg_left hrn hMr)
    calc h * aux_sym_852 * ((eq - eA) * L) ≤ h * (M * (r' + 1) * n) * ((h_step_2797 + 9 + 3 * A) * n) :=
          mul_le_mul (mul_le_mul_of_nonneg_left a2 hh) a1 (mul_nonneg (by linarith) h_step_14704)
            (mul_nonneg hh (mul_nonneg hMr aux_sym_1930))
      _ = (h_step_2797 + 9 + 3 * A) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h4 : C₁ * h * (M * (r' + 1)) * ρ * (h_step_2797 * r + 1) ≤
      C₁ * (A + 2) * (h_step_2797 + 1) * (h * M * (r' + 1) * n ^ 2) := by
    have a1 : ρ ≤ (A + 2) * n := by rw [hρ]; linarith
    have a2 : h_step_2797 * r + 1 ≤ (h_step_2797 + 1) * n := by
      have : h_step_2797 * r ≤ h_step_2797 * n := mul_le_mul_of_nonneg_left hrn h_step_34606
      linarith
    have a0 : 0 ≤ h_step_2797 * r + 1 := by have := mul_nonneg h_step_34606 hr; linarith
    have a3 : ρ * (h_step_2797 * r + 1) ≤ (A + 2) * n * ((h_step_2797 + 1) * n) :=
      mul_le_mul a1 a2 a0 (mul_nonneg (by linarith) aux_sym_1930)
    calc C₁ * h * (M * (r' + 1)) * ρ * (h_step_2797 * r + 1)
        = C₁ * (h * M * (r' + 1)) * (ρ * (h_step_2797 * r + 1)) := by ring
      _ ≤ C₁ * (h * M * (r' + 1)) * ((A + 2) * n * ((h_step_2797 + 1) * n)) :=
          mul_le_mul_of_nonneg_left a3 (mul_nonneg hC₁ hB)
      _ = C₁ * (A + 2) * (h_step_2797 + 1) * (h * M * (r' + 1) * n ^ 2) := by ring
  have h5 : h ≤ h * M * (r' + 1) * n ^ 2 := by
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    have hm1 : 1 ≤ M * (r' + 1) := one_le_mul_of_one_le_of_one_le hM (by linarith)
    calc h ≤ h * (M * (r' + 1) * n ^ 2) :=
          le_mul_of_one_le_right hh (one_le_mul_of_one_le_of_one_le hm1 hn2)
      _ = h * M * (r' + 1) * n ^ 2 := by ring
  have aux_sym_10106 : C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2) ≤
      C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by
    calc C₃ * h * (M * (r' + 1)) * N * (n ^ 2 + ε * n * (e' * L) ^ 2)
        ≤ C₃ * h * (M * (r' + 1)) * N * ((1 + K₁) * n ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (mul_nonneg (mul_nonneg (mul_nonneg h_step_28926 hh) hMr) aux_sym_6804)
      _ = C₃ * (1 + K₁) * (h * M * (r' + 1) * N * n ^ 2) := by ring
  have hK : 0 ≤ (6 * A + 11 + h_step_2797) + C₁ * (A + 2) * (h_step_2797 + 1) + 2 + C₃ * (1 + K₁) := by
    have := mul_nonneg (mul_nonneg hC₁ (by linarith : (0 : ℝ) ≤ A + 2))
      (by linarith : (0 : ℝ) ≤ h_step_2797 + 1)
    have := mul_nonneg h_step_28926 (by linarith : (0 : ℝ) ≤ 1 + K₁)
    linarith
  have h7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_step_27243 hP) hK
  have e0 : h ≤ N * h := le_mul_of_one_le_left hh hN
  have e1 := mul_le_mul_of_nonneg_left h1 aux_sym_6804
  have e2 := mul_le_mul_of_nonneg_left h2 aux_sym_6804
  have aux_sym_7858 := mul_le_mul_of_nonneg_left h3 aux_sym_6804
  have aux_sym_755 := mul_le_mul_of_nonneg_left h4 aux_sym_6804
  have aux_sym_6595 := mul_le_mul_of_nonneg_left h5 aux_sym_6804
  linarith

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs1127
