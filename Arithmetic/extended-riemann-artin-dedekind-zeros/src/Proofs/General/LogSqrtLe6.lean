module
public import Mathlib

@[expose] public section

noncomputable section
namespace aux_sym_9833

theorem sqrt_le_lem_92 {r r₁ N z e e' : ℝ} (hr₁ : 0 ≤ r₁) (h_step_14112 : r₁ ≤ r) (h_step_25902 : r₁ ≤ Real.sqrt (N * z))
    (hN : 1 ≤ N) (hz : 1 ≤ z) (he : 0 < e) (he1 : e ≤ 1 / 100) (hNe : N * e ≤ 1 / 10) (he'0 : 0 ≤ e')
    (aux_sym_7719 : e' ≤ 1) : r₁ + (2 * e' + 63 * N * e) ≤ Real.sqrt (r ^ 2 + 10 ^ 4 * N ^ 2 * (e' + e) * z) := by
  have h_step_55697 : 1 ≤ N * z := by nlinarith
  have hsq : Real.sqrt (N * z) ≤ N * z := by
    calc Real.sqrt (N * z) ≤ Real.sqrt ((N * z) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N * z := Real.sqrt_sq (by linarith)
  have hr₁' : r₁ ≤ N * z := h_step_25902.trans hsq
  have hc0 : 0 ≤ 2 * e' + 63 * N * e := by positivity
  rw [Real.le_sqrt (by positivity) (by positivity)]
  have h1 : r₁ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr₁ h_step_14112 2
  have h2 : r₁ * (2 * e' + 63 * N * e) ≤ (N * z) * (2 * e' + 63 * N * e) :=
    mul_le_mul_of_nonneg_right hr₁' hc0
  have h_step_1092 : 0 ≤ z * e' := by positivity
  have hNN : N ≤ N ^ 2 := by nlinarith
  have h_step_7690 : 1 ≤ N ^ 2 * z := by nlinarith
  have hA : N * (z * e') ≤ N ^ 2 * (z * e') := mul_le_mul_of_nonneg_right hNN h_step_1092
  have hB1 : e' * e' ≤ 1 * e' := mul_le_mul_of_nonneg_right aux_sym_7719 he'0
  have aux_sym_4104 : 1 * e' ≤ (N ^ 2 * z) * e' := mul_le_mul_of_nonneg_right h_step_7690 he'0
  have aux_sym_9197 : e * e ≤ z * e := mul_le_mul_of_nonneg_right (by linarith) he.le
  have hC : N ^ 2 * (e * e) ≤ N ^ 2 * (z * e) := mul_le_mul_of_nonneg_left aux_sym_9197 (by positivity)
  have hD1 : (N * e') * e ≤ (N * e') * 1 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have aux_sym_8433 : N * e' ≤ (N ^ 2 * z) * e' := by
    have : N ≤ N ^ 2 * z := by nlinarith
    exact mul_le_mul_of_nonneg_right this he'0
  have h_step_55469 : 0 ≤ N ^ 2 * z * e' := by positivity
  have h_step_3163 : 0 ≤ N ^ 2 * z * e := by positivity
  nlinarith

theorem log_le_lem_64 {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_step_41074 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    8 * (N * (G + 2)) * N ^ 3 * (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) /
      (e / 4) ^ 3 ≤ Λ := by
  set S' := N * (G + 2) with hS'
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_11553 : N ≤ G := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_39601 : 0 < S' := by positivity
  have h_step_14977 : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_step_11553 (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by
    rw [le_div_iff₀ he]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have aux_sym_5417 : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  set I := N * G + 2000 * N * S' * Real.log (2 * S' / e) with hI
  have hI0 : 0 ≤ I := by positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h_step_11553 (by linarith)) (by positivity) (by norm_num)
      have aux_sym_7803 : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_5417 (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul h_step_11553 hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hpre : 8 * S' * N ^ 3 ≤ 16 * G ^ 5 := by
    have aux_sym_4271 : N ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ aux_sym_6804 h_step_11553 3
    have : S' * N ^ 3 ≤ (2 * G ^ 2) * G ^ 3 := mul_le_mul h_step_14977 aux_sym_4271 (by positivity) (by positivity)
    nlinarith
  have h_step_23409 : G ^ 20 ≤ Λ * e ^ 4 := by
    have h_step_15621 : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 4 = G ^ 20 * (1 / e) ^ 16 := by field_simp
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 16 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_15621)
    have h3 : (G / e) ^ 20 * e ^ 4 ≤ Λ * e ^ 4 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have h_step_46964 : (10 : ℝ) ^ 20 ≤ G ^ 10 := by
    calc (10 : ℝ) ^ 20 = (100 : ℝ) ^ 10 := by norm_num
      _ ≤ G ^ 10 := pow_le_pow_left₀ (by norm_num) hG 10
  have h_step_34892 : 16 * G ^ 5 * (16001 * G ^ 5) * 64 ≤ Λ * e ^ 4 := by
    have : 16 * G ^ 5 * (16001 * G ^ 5) * 64 = 16385024 * G ^ 10 := by ring
    have h_step_41701 : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    nlinarith
  rw [div_le_iff₀ (by positivity)]
  have aux_sym_8200 : (8 * S' * N ^ 3 * I) * e ≤ 16 * G ^ 5 * (16001 * G ^ 5) := by
    have := mul_le_mul hpre hinner (by positivity) (by positivity)
    calc (8 * S' * N ^ 3 * I) * e = 8 * S' * N ^ 3 * (e * I) := by ring
      _ ≤ _ := this
  have hfin : (8 * S' * N ^ 3 * I) * e ≤ (Λ * (e / 4) ^ 3) * e := by
    have : (Λ * (e / 4) ^ 3) * e = Λ * e ^ 4 / 64 := by ring
    rw [this]; linarith
  exact le_of_mul_le_mul_right hfin he

theorem log_le_lem_795 {G e N Λ B : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_step_41074 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) (hB : B ^ 2 ≤ Λ) :
    (B + (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) +
        2000 * (2 * (N * (G + 2)) + 1) * (2 * (2 * (N * (G + 2)) + 1) / (e / 64))) /
      (e ^ 2 / (512 * (2 * (N * (G + 2)) + 1)) * Λ) ≤ 1 / 10 := by
  set M := N * (G + 2) with hM
  set T := 2 * M + 1 with hT
  set I := N * G + 2000 * N * M * Real.log (2 * M / e) with hI
  set W := 2000 * T * (2 * T / (e / 64)) with hW
  have he0 : e ≠ 0 := he.ne'
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have h_step_11553 : N ≤ G := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have hM1 : 1 ≤ M := by
    have := mul_le_mul hN (show (1 : ℝ) ≤ G + 2 by linarith) zero_le_one aux_sym_6804
    linarith
  have h_step_35702 : 2 * G ≤ G ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ G by linarith) h_step_41509
    linarith
  have h_step_35219 : M ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_step_11553 (by linarith)
    linarith
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_24761 : T ≤ 5 * G ^ 2 := by linarith
  have hq : 1 ≤ 2 * M / e := by rw [le_div_iff₀ he]; linarith
  have h_step_46413 : 0 ≤ Real.log (2 * M / e) := Real.log_nonneg hq
  have aux_sym_5417 : Real.log (2 * M / e) ≤ 2 * M / e :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) he)).trans (by linarith)
  have hIe : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have h_step_15080 : N * G ≤ G * G := mul_le_mul_of_nonneg_right h_step_11553 h_step_41509
      have h_step_24459 : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      have : e * (N * G) ≤ 1 * (N * G) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg aux_sym_6804 h_step_41509)
      linarith
    have h2 : e * (2000 * N * M * Real.log (2 * M / e)) ≤ 4000 * N * M ^ 2 := by
      have hk : 0 ≤ 2000 * N * M := mul_nonneg (mul_nonneg (by norm_num) aux_sym_6804) (by linarith)
      have : e * (2000 * N * M * Real.log (2 * M / e)) ≤ e * (2000 * N * M * (2 * M / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left aux_sym_5417 hk) he.le
      have heq : e * (2000 * N * M * (2 * M / e)) = 4000 * N * M ^ 2 := by
        field_simp <;> ring
      linarith
    have h3 : 4000 * N * M ^ 2 ≤ 16000 * G ^ 5 := by
      have hM2 : M ^ 2 ≤ (2 * G ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_35219 2
      have h_step_21206 : M ^ 2 ≤ 4 * G ^ 4 := by linarith
      have : N * M ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul h_step_11553 h_step_21206 (by positivity) h_step_41509
      linarith
    have hsplit : e * I = e * (N * G) + e * (2000 * N * M * Real.log (2 * M / e)) := by
      rw [hI]; ring
    linarith
  have h_step_39866 : e * W = 256000 * T ^ 2 := by
    rw [hW]; field_simp <;> ring
  have h_step_53572 : 0 < Λ := lt_of_lt_of_le (pow_pos (div_pos (by linarith) he) 20) hΛ
  set s := Real.sqrt Λ with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = Λ := Real.sq_sqrt h_step_53572.le
  have hBs : B ≤ s := (le_abs_self B).trans (Real.abs_le_sqrt hB)
  have hQ : (G / e) ^ 10 ≤ s := by
    have h1 := Real.sqrt_le_sqrt hΛ
    rwa [show (G / e) ^ 20 = ((G / e) ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h1
  have hY : G ^ 10 ≤ e ^ 2 * s := by
    have h_step_23409 : G ^ 10 = e ^ 10 * (G / e) ^ 10 := by
      field_simp
    have h_step_28178 : e ^ 10 ≤ e ^ 2 := pow_le_pow_of_le_one he.le (by linarith) (by norm_num)
    calc G ^ 10 = e ^ 10 * (G / e) ^ 10 := h_step_23409
      _ ≤ e ^ 2 * (G / e) ^ 10 := mul_le_mul_of_nonneg_right h_step_28178 (by positivity)
      _ ≤ e ^ 2 * s := mul_le_mul_of_nonneg_left hQ (by positivity)
  have h_step_54353 : 0 ≤ e * s := mul_nonneg he.le hs0
  have hXY : e ^ 2 * s ≤ e * s := by
    have : e ^ 2 ≤ e := by
      have h := mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith) he.le
      linarith
    exact mul_le_mul_of_nonneg_right this hs0
  have h_step_27857 : G ^ 10 ≤ e * s := hY.trans hXY
  have hP : e * B + e * I + e * W ≤ e * s + 6416001 * G ^ 5 := by
    have h1 : e * B ≤ e * s := mul_le_mul_of_nonneg_left hBs he.le
    have aux_sym_10464 : T ^ 2 ≤ (5 * G ^ 2) ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_24761 2
    have h_step_8898 : G ^ 4 ≤ G ^ 5 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
    linarith
  have aux_sym_6163 : 0 ≤ G ^ 5 := pow_nonneg h_step_41509 5
  have h_step_31760 : (e * B + e * I + e * W) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * T) :=
    mul_le_mul_of_nonneg_right hP (by linarith)
  have h_step_48856 : (e * s + 6416001 * G ^ 5) * (5120 * T) ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have aux_sym_1374 : (51200 : ℝ) ≤ G ^ 8 :=
    calc (51200 : ℝ) ≤ 100 ^ 8 := by norm_num
      _ ≤ G ^ 8 := pow_le_pow_left₀ (by norm_num) hG 8
  have h_step_45095 : (328499251200 : ℝ) ≤ G ^ 13 :=
    calc (328499251200 : ℝ) ≤ 100 ^ 13 := by norm_num
      _ ≤ G ^ 13 := pow_le_pow_left₀ (by norm_num) hG 13
  have aux_sym_5369 : 51200 * (G ^ 2 * (e * s)) ≤ G ^ 8 * (G ^ 2 * (e * s)) :=
    mul_le_mul_of_nonneg_right aux_sym_1374 (mul_nonneg (sq_nonneg G) h_step_54353)
  have aux_sym_4354 : 328499251200 * G ^ 7 ≤ G ^ 13 * G ^ 7 := mul_le_mul_of_nonneg_right h_step_45095 (pow_nonneg h_step_41509 7)
  have aux_sym_10335 : G ^ 10 * G ^ 10 ≤ G ^ 10 * (e * s) := mul_le_mul_of_nonneg_left h_step_27857 (pow_nonneg h_step_41509 10)
  have key : e * ((B + I + W) * (5120 * T)) ≤ e * (e ^ 2 * Λ) :=
    calc e * ((B + I + W) * (5120 * T)) = (e * B + e * I + e * W) * (5120 * T) := by ring
      _ ≤ (e * s + 6416001 * G ^ 5) * (5120 * (5 * G ^ 2)) := h_step_31760.trans h_step_48856
      _ ≤ (e * s) * G ^ 10 := by linarith
      _ ≤ (e * s) * (e ^ 2 * s) := mul_le_mul_of_nonneg_left hY h_step_54353
      _ = e * (e ^ 2 * Λ) := by rw [← hss]; ring
  have h_step_7688 : (B + I + W) * (5120 * T) ≤ e ^ 2 * Λ := le_of_mul_le_mul_left key he
  have hD : 0 < e ^ 2 / (512 * T) * Λ := mul_pos (div_pos (pow_pos he 2) (by linarith)) h_step_53572
  rw [div_le_iff₀ hD]
  have aux_sym_8919 : 1 / 10 * (e ^ 2 / (512 * T) * Λ) = e ^ 2 * Λ / (5120 * T) := by
    field_simp <;> ring
  rw [aux_sym_8919, le_div_iff₀ (by linarith)]
  exact h_step_7688

end aux_sym_9833
