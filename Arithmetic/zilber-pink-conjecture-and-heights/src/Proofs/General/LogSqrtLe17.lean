module
public import Proofs.General.LogSqrtLe6

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305.LogSqrtNs12

theorem aux_sym_33 {G e N c : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_step_41074 : 10 * N ≤ G) (hc0 : 0 ≤ c) (hc : c ≤ G) :
    e * (N * G + c * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ≤ G ^ 7 := by
  set M := N * (G + 2) with hM
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have h_step_11553 : N ≤ G := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by nlinarith
  have h_step_35219 : M ≤ 2 * G ^ 2 := by nlinarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have aux_sym_5417 : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have h1 : e * (N * G) ≤ G ^ 2 := by nlinarith
  have hk : 0 ≤ c * N * M := by positivity
  have h2 : e * (c * N * M * Real.log (2 * M / e)) ≤ 2 * c * N * M ^ 2 := by
    have : e * (c * N * M * Real.log (2 * M / e)) ≤ e * (c * N * M * (2 * M / e)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_5417 hk) he.le
    have heq : e * (c * N * M * (2 * M / e)) = 2 * c * N * M ^ 2 := by field_simp
    linarith
  have hM2 : M ^ 2 ≤ 4 * G ^ 4 := by nlinarith
  have h_step_7475 : c * N ≤ G * G := mul_le_mul hc h_step_11553 aux_sym_6804 h_step_41509
  have h3 : 2 * c * N * M ^ 2 ≤ 8 * G ^ 6 := by
    have := mul_le_mul h_step_7475 hM2 (sq_nonneg M) (by positivity)
    nlinarith
  have aux_sym_9153 : 9 * G ^ 6 ≤ G ^ 7 := by
    have : 9 * G ^ 6 ≤ G * G ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith [show G * G ^ 6 = G ^ 7 by ring]
  have h_step_24140 : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have hsplit : e * (N * G + c * N * M * Real.log (2 * M / e)) =
      e * (N * G) + e * (c * N * M * Real.log (2 * M / e)) := by ring
  rw [hsplit]
  linarith

theorem aux_le_lem_5500 {G e N Λ d I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_step_41074 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ G) (hI0 : 0 ≤ I)
    (hI : e * I ≤ G ^ 7) :
    d * (8 * (N * (G + 2)) * N ^ 3 * I) / (e / 4) ^ 3 ≤ Λ := by
  set M := N * (G + 2) with hM
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have h_step_11553 : N ≤ G := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_35219 : M ≤ 2 * G ^ 2 := by nlinarith
  have aux_sym_7333 : 0 ≤ M := by positivity
  have aux_sym_4271 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_6804 h_step_11553 3
  have h_step_53173 : d * M ≤ G * (2 * G ^ 2) := mul_le_mul hd h_step_35219 aux_sym_7333 h_step_41509
  have h_step_52141 : d * M * N ^ 3 ≤ 2 * G ^ 6 := by
    have := mul_le_mul h_step_53173 aux_sym_4271 (by positivity) (by positivity)
    nlinarith
  have hL : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) = 512 * (d * M * N ^ 3) * (e * I) := by
    field_simp; ring
  have hR : 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := by
    have h0 : 0 ≤ e * I := mul_nonneg he.le hI0
    have := mul_le_mul h_step_52141 hI h0 (by positivity)
    nlinarith
  have h_step_45095 : 1024 * G ^ 13 ≤ G ^ 20 := by
    have h7 : (1024 : ℝ) ≤ G ^ 7 :=
      calc (1024 : ℝ) ≤ 100 ^ 7 := by norm_num
        _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
    have := mul_le_mul_of_nonneg_right h7 (pow_nonneg h_step_41509 13)
    nlinarith [show G ^ 7 * G ^ 13 = G ^ 20 by ring]
  have h_step_35058 : e ^ 16 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have h_step_23409 : e ^ 4 * (G / e) ^ 20 = G ^ 20 / e ^ 16 := by field_simp
  have h_step_44214 : G ^ 20 ≤ G ^ 20 / e ^ 16 := by
    rw [le_div_iff₀ (pow_pos he 16)]
    exact mul_le_of_le_one_right (pow_nonneg h_step_41509 20) h_step_35058
  have h_step_51153 : 0 < e ^ 4 := pow_pos he 4
  have key : e ^ 4 * (d * (8 * M * N ^ 3 * I) / (e / 4) ^ 3) ≤ e ^ 4 * Λ := by
    rw [hL]
    calc 512 * (d * M * N ^ 3) * (e * I) ≤ 512 * (2 * G ^ 6) * G ^ 7 := hR
      _ = 1024 * G ^ 13 := by ring
      _ ≤ G ^ 20 := h_step_45095
      _ ≤ G ^ 20 / e ^ 16 := h_step_44214
      _ = e ^ 4 * (G / e) ^ 20 := h_step_23409.symm
      _ ≤ e ^ 4 * Λ := mul_le_mul_of_nonneg_left hΛ h_step_51153.le
  exact le_of_mul_le_mul_left key h_step_51153

theorem aux_le_lem_4203 {G e N Λ B d c I : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_step_41074 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) (aux_sym_6653 : 0 ≤ d) (hd : d ≤ G)
    (hc0 : 0 ≤ c) (hc : c ≤ G) (hI0 : 0 ≤ I) (hI : e * I ≤ G ^ 7) :
    d * (B + I + c * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set W := c * T * (2 * T / (e / 64)) with hW
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have h_step_11553 : N ≤ G := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_35219 : M ≤ 2 * G ^ 2 := by nlinarith
  have aux_sym_7333 : 0 ≤ M := by positivity
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_24761 : T ≤ 5 * G ^ 2 := by nlinarith
  have h_step_39866 : e * W = 128 * c * T ^ 2 := by rw [hW]; field_simp; ring
  have aux_sym_10464 : T ^ 2 ≤ 25 * G ^ 4 := by nlinarith
  have h_step_14040 : c * T ^ 2 ≤ G * (25 * G ^ 4) := mul_le_mul hc aux_sym_10464 (sq_nonneg T) h_step_41509
  have h_step_15890 : 3200 * G ^ 5 ≤ G ^ 7 := by
    have aux_sym_7803 : (3200 : ℝ) ≤ G ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right aux_sym_7803 (pow_nonneg h_step_41509 5)
    nlinarith [show G ^ 2 * G ^ 5 = G ^ 7 by ring]
  have h_step_44084 : e * W ≤ G ^ 7 := by nlinarith
  have h_step_30850 : 0 ≤ e * W := by rw [h_step_39866]; positivity
  have h_step_53572 : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt h_step_53572.le
  have hBs : |B| ≤ s := Real.abs_le_sqrt hB
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have h_step_23409 : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by field_simp
    have h_step_28178 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := h_step_23409
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right h_step_28178 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by nlinarith
    exact mul_le_mul_of_nonneg_right this hs0
  have h_step_27857 : G ^ 10 ≤ e * s := hY.trans hXY
  have h_step_54353 : 0 ≤ e * s := mul_nonneg he.le hs0
  have h_step_12468 : e * B ≤ e * s := mul_le_mul_of_nonneg_left ((le_abs_self B).trans hBs) he.le
  have hBg : -(e * s) ≤ e * B := by
    have h : -s ≤ B := by linarith [neg_abs_le B]
    calc -(e * s) = e * (-s) := by ring
      _ ≤ e * B := mul_le_mul_of_nonneg_left h he.le
  have h_step_7425 : 0 ≤ e * I := mul_nonneg he.le hI0
  have hP : e * B + e * I + e * W ≤ e * s + 2 * G ^ 7 := by linarith only [h_step_12468, hI, h_step_44084]
  have h_step_53920 : d * (5120 * T) ≤ 25600 * G ^ 3 := by
    have h := mul_le_mul hd (show 5120 * T ≤ 5120 * (5 * G ^ 2) by linarith) (by linarith) h_step_41509
    exact h.trans (le_of_eq (by ring))
  have h_step_22379 : 0 ≤ d * (5120 * T) := by positivity
  have aux_sym_7004 : (102400 : ℝ) ≤ G ^ 7 :=
    calc (102400 : ℝ) ≤ 100 ^ 7 := by norm_num
      _ ≤ G ^ 7 := pow_le_pow_left₀ (by norm_num) hG 7
  have aux_sym_7114 : 1 ≤ G ^ 3 := one_le_pow₀ aux_sym_4939
  have h_step_46964 : 102400 * G ^ 3 ≤ G ^ 10 := by
    have := mul_le_mul_of_nonneg_right aux_sym_7004 (pow_nonneg h_step_41509 3)
    linarith only [this, show G ^ 7 * G ^ 3 = G ^ 10 by ring]
  have aux_sym_2136 : (102400 : ℝ) ≤ e * s := by linarith only [h_step_46964, aux_sym_7114, h_step_27857]
  have hfin : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) ≤ (e * s) * G ^ 10 := by
    have a1 : (e * s) * (51200 * G ^ 3) ≤ (e * s) * (G ^ 10 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h_step_46964]) h_step_54353
    have a2 : 51200 * G ^ 10 ≤ (e * s) / 2 * G ^ 10 :=
      mul_le_mul_of_nonneg_right (by linarith only [aux_sym_2136]) (by positivity)
    have a3 : (e * s) * (25600 * G ^ 3) ≤ (e * s) * (51200 * G ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [aux_sym_7114]) h_step_54353
    have e1 : (25600 * G ^ 3) * (e * s + 2 * G ^ 7) = (e * s) * (25600 * G ^ 3) + 51200 * G ^ 10 := by ring
    have e2 : (e * s) * (G ^ 10 / 2) + (e * s) / 2 * G ^ 10 = (e * s) * G ^ 10 := by ring
    rw [e1]
    linarith only [a1, a2, a3, e2]
  have key : e * (d * (B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) := by
    calc e * (d * (B + I + W) * (5120 * T)) = (d * (5120 * T)) * (e * B + e * I + e * W) := by ring
      _ ≤ (d * (5120 * T)) * (e * s + 2 * G ^ 7) := mul_le_mul_of_nonneg_left hP h_step_22379
      _ ≤ (25600 * G ^ 3) * (e * s + 2 * G ^ 7) :=
          mul_le_mul_of_nonneg_right h_step_53920 (by positivity)
      _ ≤ (e * s) * G ^ 10 := hfin
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY h_step_54353
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have h_step_7688 : d * (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) h_step_53572
  rw [div_le_iff₀ hD]
  have aux_sym_8919 : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by field_simp; ring
  rw [aux_sym_8919, le_div_iff₀ (by linarith)]
  linarith [h_step_7688]

end aux_sym_9833.Field.AuxNs305.LogSqrtNs12
