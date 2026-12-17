module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDistLe30
public import Proofs.Metric.DistLogNnreal8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.LogNnrealNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {sc : AuxStruct286}

theorem aux_le_lem_9221 (hT : auxDef_12108 sc) : 1000 * sc.T * sc.e ≤ aux_decl_302 sc 1 := by
  obtain ⟨aux_sym_4786, -, he⟩ := hT
  have aux_sym_9572 : (1000 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 4) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) aux_sym_4786)
  clear aux_sym_4786
  have h_step_41466 : 0 < sc.T := by linarith
  have hsplit : sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ)) := by
    calc sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) := by rw [Real.rpow_one]
      _ = sc.T ^ ((1 : ℝ) + -20) := (Real.rpow_add h_step_41466 _ _).symm
      _ = sc.T ^ (-(1 / 3 : ℝ) + -(56 / 3)) := by norm_num
      _ = _ := Real.rpow_add h_step_41466 _ _
  have h_step_41736 : sc.T ^ (-(56 / 3 : ℝ)) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv : sc.T ^ (-1 : ℝ) ≤ 1 / 1000 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) aux_sym_9572
  have hpos : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg h_step_41466.le _
  unfold aux_decl_302
  rw [pow_one]
  calc 1000 * sc.T * sc.e ≤ 1000 * (sc.T * sc.T ^ (-20 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he h_step_41466.le) (by norm_num)
    _ = 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ))) := by rw [hsplit]
    _ ≤ 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * (1 / 1000)) := by gcongr; linarith
    _ = sc.T ^ (-(1 / 3 : ℝ)) := by ring

theorem aux_le_lem_5866 : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_31128 := sc.aux_sym_3445
  have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.fld_2523
  have aux_sym_9278 : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 / sc.T ^ 4 * sc.T ^ 4 := by gcongr
    _ = sc.e ^ 4 := by field_simp

theorem aux_le_lem_3951 {π L : ℝ} (h0 : 0 ≤ π) (hπ : π ≤ sc.e ^ 4) (hL : π * L ≤ sc.e ^ 4) :
    Real.binEntropy π + π * L ≤ (2 * sc.e) ^ 2 := by
  have he := sc.aux_sym_1729
  have he1 := sc.aux_le_lem_4608
  have h_step_50534 : sc.e ^ 2 ≤ 1 := by nlinarith
  have h_step_51153 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hb := aux_le_lem_4596 h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ sc.e ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (sc.e ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = sc.e ^ 3 := by rw [← Real.rpow_natCast sc.e 4, ← Real.rpow_mul he.le]; norm_num
  have h_step_9279 : sc.e ^ 3 ≤ sc.e ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (sq_nonneg sc.e)
    nlinarith
  have h_step_9331 : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have := mul_le_mul_of_nonneg_left h_step_50534 (sq_nonneg sc.e)
    nlinarith
  nlinarith

theorem aux_le_lem_9267 : aux_sym_2300 (sc.τ / 5) sc.T ≤ 2 * sc.e := by
  have he := sc.aux_sym_1729
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_31128 := sc.aux_sym_3445
  have hc := aux_le_lem_5866 (sc := sc)
  have aux_sym_9278 : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h1 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left aux_sym_9278 h_step_31128.le) hc
  have h2 : sc.τ ≤ sc.e ^ 4 := by nlinarith
  unfold aux_sym_2300
  rw [show 2 * sc.e = √((2 * sc.e) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (aux_le_lem_3951 (by positivity) (by linarith) (by nlinarith))

theorem aux_le_lem_3718 (hT : auxDef_12108 sc) : 10 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
  have h_step_47979 : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_41466 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_47979
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg h_step_41466.le _
  have h_step_73 : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_step_41466.le]; norm_num
  have h_step_6040 : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [h_step_73] at h_step_47979
    exact (not_le.2 hlt) h_step_47979
  have hu2 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right h_step_6040 hu0
  rw [h_step_73]
  nlinarith

theorem log_le_lem_62 {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (h_step_41074 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ^ 2 ≤ Λ := by
  obtain ⟨S', hS'⟩ : ∃ S', S' = N * (G + 2) := ⟨_, rfl⟩
  rw [← hS']
  have aux_sym_4939 : 1 ≤ G := by linarith
  have h_step_11553 : N ≤ G := by linarith
  have aux_sym_6804 : 0 ≤ N := by linarith
  have h_step_39601 : 0 < S' := by rw [hS']; positivity
  have h_step_14977 : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right h_step_11553 (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by rw [le_div_iff₀ he]; nlinarith
  have h_step_46413 : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have aux_sym_5417 : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  obtain ⟨I, hI⟩ : ∃ I, I = N * G + 2000 * N * S' * Real.log (2 * S' / e) := ⟨_, rfl⟩
  rw [← hI]
  have hI0 : 0 ≤ I := by rw [hI]; positivity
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
  have hsq : (e * I) ^ 2 ≤ (16001 * G ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hinner 2
  have h_step_46964 : (16001 : ℝ) ^ 2 ≤ G ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have h_step_42554 : (16001 * G ^ 5) ^ 2 ≤ G ^ 20 := by
    have e1 : (16001 * G ^ 5) ^ 2 = 16001 ^ 2 * G ^ 10 := by ring
    have e2 : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right h_step_46964 (by positivity)
  have h_step_23409 : G ^ 20 ≤ Λ * e ^ 2 := by
    have h_step_15621 : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 2 = G ^ 20 * (1 / e) ^ 18 := by field_simp <;> ring
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 18 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_15621)
    have h3 : (G / e) ^ 20 * e ^ 2 ≤ Λ * e ^ 2 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have hfin : I ^ 2 * e ^ 2 ≤ Λ * e ^ 2 := by
    have : (e * I) ^ 2 = I ^ 2 * e ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hfin (by positivity)

end aux_sym_10207.aux_sym_7357.LogNnrealNs4
