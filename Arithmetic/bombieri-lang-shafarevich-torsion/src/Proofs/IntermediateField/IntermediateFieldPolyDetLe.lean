import Mathlib
import Proofs.General.AuxLemmas540
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank4
import Proofs.General.ExpEq
import Proofs.Integration.IntegralMvpolyPoly
import Proofs.Convex.ConvexMvpolyPoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.AuxNs4084

noncomputable section

theorem aux_sym_1341 {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem aux_le_lem_9531 {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem aux_le_lem_8384 {V A c : ℝ} (hV : 2 ≤ V) (h_step_1720 : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := aux_le_lem_9531 hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (aux_sym_1341 hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with h_step_28935
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have h_step_11541 : (2048 : ℝ) ≤ V ^ 11 := by
    have := aux_sym_1341 hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [h_step_28935, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul h_step_1720 hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have aux_sym_7098 : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have aux_sym_9858 : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right h_step_11541 (by positivity)
  nlinarith

theorem aux_le_lem_6605 {V A : ℝ} (hV : 2 ≤ V) (h_step_1720 : A ≤ V) (B : ℕ) :
    aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold aux_sym_1422.G.AuxNs6778.aux_sym_2730
  exact aux_le_lem_8384 hV h_step_1720 (by norm_num) 6 B (by norm_num)

theorem aux_le_lem_1795 {V A : ℝ} (hV : 2 ≤ V) (h_step_1720 : A ≤ V) (B : ℕ) :
    aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold aux_sym_1422.G.AuxNs6778.aux_sym_2730
  exact aux_le_lem_8384 hV h_step_1720 (by norm_num) 9 B (by norm_num)

theorem aux_le_lem_5703 {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B m := by
  unfold aux_sym_1422.G.AuxNs6778.aux_sym_2730
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem aux_le_lem_273 {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (h_step_1720 : A ≤ V) (B : ℕ) :
    aux_sym_1422.G.AuxNs6778.aux_sym_173 A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2))) := by
  have hV1 := aux_le_lem_9531 hV
  unfold aux_sym_1422.G.AuxNs6778.aux_sym_173
  have hk := aux_le_lem_6605 hV h_step_1720 B
  have aux_sym_6142 : 0 ≤ aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 6 := by linarith [aux_le_lem_5703 hA1 B 6]
  have aux_sym_10106 : (6 : ℝ) ≤ V ^ 3 := by
    have := aux_sym_1341 hV 3
    norm_num at this
    linarith
  have hc : aux_sym_8266.auxDef_1228 ^ 2 ≤ V ^ 14400 := by
    unfold aux_sym_8266.auxDef_1228
    have h_step_42554 : (10 : ℝ) ≤ V ^ 4 := by
      have := aux_sym_1341 hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) h_step_42554 _
      _ = V ^ 14400 := by rw [← pow_mul]
  have h_step_27779 : (360 : ℝ) ≤ V ^ 9 := by
    have := aux_sym_1341 hV 9
    norm_num at this
    linarith
  have hkp : aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 6 ^ (aux_sym_8266.aux_sym_5336 + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2)) := by
    calc aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 6 ^ (aux_sym_8266.aux_sym_5336 + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (aux_sym_8266.aux_sym_5336 + 2) :=
          pow_le_pow_left₀ aux_sym_6142 hk _
      _ = _ := by rw [← pow_mul]
  have aux_sym_7472 : 360 * aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 6 ^ (aux_sym_8266.aux_sym_5336 + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2))]
    exact mul_le_mul h_step_27779 hkp (pow_nonneg aux_sym_6142 _) (pow_nonneg (by linarith) _)
  have h_step_715 : (360 * aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 6 ^ (aux_sym_8266.aux_sym_5336 + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2))) := by
    calc (360 * aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 6 ^ (aux_sym_8266.aux_sym_5336 + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg aux_sym_6142 _)) aux_sym_7472 _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2))), pow_add V 3 14400]
  have h_step_10401 : 0 ≤ aux_sym_8266.auxDef_1228 ^ 2 := sq_nonneg _
  have t1 : 6 * aux_sym_8266.auxDef_1228 ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul aux_sym_10106 hc h_step_10401 (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 h_step_715 (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg aux_sym_6142 _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem aux_le_lem_2062 {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (h_step_1720 : A ≤ V) (B : ℕ) :
    aux_sym_1422.G.AuxNs6778.aux_decl_363 A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * aux_sym_8266.aux_sym_5336)) := by
  have hV1 := aux_le_lem_9531 hV
  unfold aux_sym_1422.G.AuxNs6778.aux_decl_363
  have hk := aux_le_lem_1795 hV h_step_1720 B
  have aux_sym_6640 := aux_le_lem_5703 hA1 B 72
  have hkp : aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 ≤ V ^ ((12 + 9 * (B + 4)) * aux_sym_8266.aux_sym_5336) := by
    calc aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 ≤ (V ^ (12 + 9 * (B + 4))) ^ aux_sym_8266.aux_sym_5336 :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have h_step_36274 : 1 ≤ aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 := one_le_pow₀ aux_sym_6640
  have h_step_42554 : (1024 : ℝ) ≤ V ^ 10 := by
    have := aux_sym_1341 hV 10
    norm_num at this
    linarith
  have aux_sym_7472 : 576 * aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * aux_sym_8266.aux_sym_5336) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * aux_sym_8266.aux_sym_5336)]
    have : 576 * aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 + 15 ≤
        1024 * aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 := by linarith
    refine this.trans ?_
    exact mul_le_mul h_step_42554 hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * aux_sym_1422.G.AuxNs6778.aux_sym_2730 A B 72 ^ aux_sym_8266.aux_sym_5336 + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * aux_sym_8266.aux_sym_5336)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) aux_sym_7472 _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem aux_le_lem_6594 (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (aux_sym_8266.aux_sym_5336 + 2)) +
      2 * aux_sym_1422.G.AuxNs6778.aux_sym_10288 B ≤ AuxNs1566.aux_sym_10288 B := by
  unfold aux_sym_1422.G.AuxNs6778.aux_sym_10288 AuxNs1566.aux_sym_10288 aux_sym_8266.aux_sym_5336
  norm_num
  nlinarith

theorem aux_le_lem_6044 (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * aux_sym_8266.aux_sym_5336) + aux_sym_1422.G.AuxNs6778.aux_sym_10288 B ≤ AuxNs1566.aux_sym_10288 B := by
  unfold aux_sym_1422.G.AuxNs6778.aux_sym_10288 AuxNs1566.aux_sym_10288 aux_sym_8266.aux_sym_5336
  norm_num
  nlinarith

theorem aux_le_lem_2229 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    aux_sym_1422.G.aux_sym_8729 A B d ≤ (2 * A * m) ^ AuxNs1566.aux_sym_10288 B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have h_step_37784 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with h_step_9243
  have hV : 2 ≤ V := by nlinarith
  have hV1 := aux_le_lem_9531 hV
  have h_step_1720 : A ≤ V := by nlinarith
  have h_step_25696 : (m : ℝ) ≤ V := by nlinarith
  have h1 := aux_sym_1422.G.AuxNs6778.aux_le_lem_2717 A (by linarith) B d hd
  have h2 := aux_le_lem_273 hV hA1 h_step_1720 B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ aux_sym_1422.G.AuxNs6778.aux_sym_10288 B ≤ V ^ (2 * aux_sym_1422.G.AuxNs6778.aux_sym_10288 B) := by
    calc (d : ℝ) ^ aux_sym_1422.G.AuxNs6778.aux_sym_10288 B ≤ (V ^ 2) ^ aux_sym_1422.G.AuxNs6778.aux_sym_10288 B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (aux_le_lem_6594 B)

theorem aux_le_lem_6915 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    aux_sym_1422.G.aux_sym_5471 A B d 15 ≤ (2 * A * m) ^ AuxNs1566.aux_sym_10288 B := by
  have h_step_37784 : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with h_step_9243
  have hV : 2 ≤ V := by nlinarith
  have hV1 := aux_le_lem_9531 hV
  have h_step_1720 : A ≤ V := by nlinarith
  have h_step_25696 : (m : ℝ) ≤ V := by nlinarith
  have h1 := aux_sym_1422.G.AuxNs6778.aux_le_lem_3313 A (by linarith) B d hd 15 (by norm_num)
  have h2 := aux_le_lem_2062 hV hA1 h_step_1720 B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) h_step_25696
  have h3 : (d : ℝ) ^ aux_sym_1422.G.AuxNs6778.aux_sym_10288 B ≤ V ^ aux_sym_1422.G.AuxNs6778.aux_sym_10288 B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (aux_le_lem_6044 B)

end

end AuxNs1566.AuxNs4084

namespace AuxNs1566.AuxNs4084

open aux_sym_1422

noncomputable section

theorem finrank_le_of_intermediate_field_complex_lem_2 (hW : AuxNs1566.aux_sym_5737) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : aux_sym_8266.numberFieldFinrankDef_51 A B)
    (aux_sym_849 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ aux_sym_849) (h_step_23458 : ℂ) (b c : ℤ) (h_step_31128 : h_step_23458 ∈ AuxNs14)
    (hq : h_step_23458 ^ 2 + (b : ℂ) * h_step_23458 + (c : ℂ) = 0) (hj0 : aux_sym_5590 h_step_23458 ∈ aux_sym_849)
    (hsq : ∃ r ∈ aux_sym_849, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ aux_sym_849 : ℝ)) *
        (aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) : ℝ) ^ aux_sym_8266.aux_sym_5336 + 15) ^ 4 := by
  obtain ⟨r, h_step_30275, aux_sym_4352⟩ := hsq
  have aux_sym_6653 : 1 ≤ Module.finrank ℚ aux_sym_849 := Module.finrank_pos
  have h_step_46971 : (1 : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) : ℝ) ^ aux_sym_8266.aux_sym_5336 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) by
      have := aux_sym_8266.aux_le_lem_10062 hA B (show 1 ≤ 6 * Module.finrank ℚ aux_sym_849 by omega); omega))
  set K' : ℝ := (aux_sym_8266.aux_sym_2312 A B (6 * Module.finrank ℚ aux_sym_849) : ℝ) ^ aux_sym_8266.aux_sym_5336 with hK'
  set d0 : ℝ := (Module.finrank ℚ aux_sym_849 : ℝ) with h_step_38676
  have h_step_20583 : (1 : ℝ) ≤ d0 := by rw [h_step_38676]; exact_mod_cast aux_sym_6653
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with aux_sym_5944
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < h_step_23458.im := h_step_31128
  have h_step_9984 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_step_23458.im ^ 2 := by
    have aux_sym_8919 := congrArg Complex.re hq
    have aux_sym_6739 := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at aux_sym_8919 aux_sym_6739
    have hb : (b : ℝ) = -2 * h_step_23458.re := by
      have e : ((b : ℝ) + 2 * h_step_23458.re) * h_step_23458.im = 0 := by linear_combination aux_sym_6739
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_step_23458.im ^ 2 := by
      push_cast
      rw [hb] at aux_sym_8919 ⊢
      linear_combination (-4) * aux_sym_8919
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ h_step_23458.im
  · have aux_sym_5417 := hW.1 h_step_23458 hY
    obtain ⟨d1, N, aux_sym_1538, hN1, hNX, h_step_34582, h_step_49023⟩ :=
      aux_sym_1422.G.AuxNs4928.aux_lem_11305 A B hA hU aux_sym_849 hF0 h_step_23458 b c h_step_31128 hq hj0 r h_step_30275 aux_sym_4352
    have h_step_36385 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_step_35174 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_step_35174 h_step_36385
    have h_step_48209 : (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast aux_sym_1422.G.AuxNs4928.aux_le_lem_7737 (by linarith) B aux_sym_1538) _
    have hK0 : (0 : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 := pow_nonneg (Nat.cast_nonneg _) _
    rcases h_step_49023 with hc1 | aux_sym_514
    · have h1 : (N : ℝ) ≤ (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 := by exact_mod_cast hc1
      have h_step_50919 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast              h_step_34582
      have aux_sym_1266 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ aux_sym_1266 (by norm_num)
    · have h_step_33088 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := aux_sym_1422.G.aux_lem_11194 X hX1
      have h_step_26653 : 0 ≤ (d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 := mul_nonneg (Nat.cast_nonneg _) hK0
      have h_step_12493 : (d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [h_step_38676]; exact_mod_cast aux_sym_1538) h_step_48209 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans h_step_33088 hq4) h_step_26653
      have h_step_22923 : 2 * Real.pi * h_step_23458.im - 10 ≤
          8 * ((d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans aux_sym_5417 aux_sym_514) h2
        linarith
      have h_step_8033 : 8 * ((d1 : ℝ) * (aux_sym_8266.aux_sym_2312 A B d1 : ℝ) ^ aux_sym_8266.aux_sym_5336) + 15 ≤ Z := by
        rw [aux_sym_5944]
        linarith
      exact aux_sym_1422.G.AuxNs4928.aux_le_lem_3595 X h_step_23458.im 10 _ Z 15 hy h_step_9984 hX1 h_step_26653 h_step_8033 (by norm_num)
        (by norm_num) h_step_22923
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [h_step_9984]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem finrank_le_of_intermediate_field_complex_lem (hW : AuxNs1566.aux_sym_5737) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : aux_sym_8266.numberFieldFinrankDef_51 A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (aux_sym_7610 : complexDef_637 x) :
    AuxNs1566.AuxNs5915 (aux_sym_1422.G.aux_sym_5471 A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ aux_sym_1422.G.aux_sym_5471 A B (Module.finrank ℚ F) 15 ∧ complexDef_349 N x x := by
  obtain ⟨τ, a0, aux_sym_3389, c0, ha0, aux_sym_2439, rfl⟩ := aux_sym_7610
  obtain ⟨a, b, c, ha, hp, hq⟩ := aux_sym_1422.G.AuxNs4928.complex_eq_zero_lem (τ : ℂ) a0 aux_sym_3389 c0 ha0 aux_sym_2439
  have hτ : (τ : ℂ) ∈ AuxNs14 := τ.im_pos
  have h_step_6866 : aux_sym_5590 (τ : ℂ) ∈ F := by rw [complex_eq_lem_22]; exact hx
  obtain ⟨F', h_step_29833, h_step_8967, aux_sym_8921, hj, r, h_step_26005, aux_sym_4352⟩ :=
    aux_sym_1422.G.aux_lem_26083 F hF τ a b c hτ ha hp hq h_step_6866
  have h_step_16164 : (a : ℂ) * τ ∈ AuxNs14 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, h_step_26005, by rw [aux_sym_4352, hD]⟩
  have aux_sym_7917 := finrank_le_of_intermediate_field_complex_lem_2 hW A B hA hU F' h_step_8967 ((a : ℂ) * τ) b (a * c) h_step_16164 hq' hj hsq
  rw [hD] at aux_sym_7917
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ aux_sym_1422.G.aux_sym_5471 A B (Module.finrank ℚ F) 15 :=
    le_trans aux_sym_7917 (aux_sym_1422.G.AuxNs4928.aux_lem_7618 (by linarith) B aux_sym_8921 (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := aux_sym_1422.J.aux_lem_16899.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := aux_sym_1422.J.aux_lem_16899.2.1.1 (aux_sym_1422.J.matrixDef_310 a b c κ) τ τ hτ hM
  rw [aux_sym_1422.J.MatrixDetNs27.aux_eq_lem_16393 hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [complex_eq_lem_22] at hrel
  set g := (aux_sym_1422.J.matrixDef_310 a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have h_step_26496 : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [h_step_26496]
  have h_step_9441 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans h_step_9441 hbd'

end

end AuxNs1566.AuxNs4084

namespace AuxNs1566.AuxNs4084

noncomputable section

theorem of_complex_lem_176 {X Y : ℝ} {x : ℂ} (h : AuxNs1566.AuxNs5915 X x) (hXY : X ≤ Y) : AuxNs1566.AuxNs5915 Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField aux_sym_1422 aux_sym_1422.C in
theorem le_of_poly_complex_lem_5 (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : aux_sym_8266.numberFieldFinrankDef_51 A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (aux_sym_3604 t) x)
    (hya : IsAlgebraic (aux_sym_3604 t) y) (hdx : (minpoly (aux_sym_3604 t) x).natDegree ≤ m)
    (hdy : (minpoly (aux_sym_3604 t) y).natDegree ≤ m) (h_step_36138 : ¬ complexDef_637 x) (aux_sym_3024 : complexDef_349 N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ AuxNs1566.aux_sym_10288 B := by
  classical
  have aux_sym_6184 : aux_sym_1872 := aux_lem_10704 aux_sym_1422.G.aux_lem_11093
  have aux_sym_2909 : aux_sym_6164 := aux_lem_12005
  have aux_sym_8179 : aux_sym_8862 := aux_lem_2668
  have h_step_41509 : aux_sym_4746 := aux_lem_21909
  have h_step_17952 : aux_sym_1422.G.auxDef_12186 := aux_sym_1422.G.aux_lem_17992
  have h_step_21902 : aux_sym_1422.J.complexDef_616 := aux_sym_1422.J.aux_lem_4817
  have hfin := aux_sym_6184 A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact h_step_36138 (AuxNs2065.of_complex_aeval_lem_2 h_step_41509 h_step_17952 h_step_21902 c' x hc'.1 (AuxNs2065.of_complex_lem_513 c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd aux_sym_3024 (of_complex_lem_649 _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := aux_sym_2909 N hN
  have hxy := (hΨ x y).1 aux_sym_3024
  obtain ⟨a, x', y', h_step_22186, h_step_14100, h_step_11672, hP⟩ := aux_sym_8179 r t ht m x y hxa hya hdx hdy b hbx
  have h_step_43319 : complexDef_349 N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (AuxNs2065.mvpolyPolyEvalDef_2 (Ψ j)) (by
      rw [AuxNs2065.mvpoly_aeval_eq_of_poly_lem_6]
      simpa using hxy j)
    rw [AuxNs2065.mvpoly_aeval_eq_of_poly_lem_6] at h1
    simpa using h1
  have h_step_22958 : ¬ complexDef_637 (x' : ℂ) := by
    intro aux_sym_7610
    apply h_step_22186
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨aux_sym_7610, x'.2, h_step_14100⟩
  have hix := AuxNs2065.of_complex_lem_513 (x' : ℂ) x'.2
  have h_step_14855 := AuxNs2065.of_complex_lem_513 (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_step_14855
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := aux_sym_1422.G.aux_lem_28452 A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_step_22958 h_step_43319
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank h_step_14855]
    exact Nat.mul_le_mul h_step_14100 h_step_11672
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (aux_le_lem_2229 hA B _ m hpos hfr)

open Polynomial IntermediateField aux_sym_1422 aux_sym_1422.C in
theorem aux_decl_411 (hW : AuxNs1566.aux_sym_5737) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : aux_sym_8266.numberFieldFinrankDef_51 A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (aux_sym_3604 t) x).natDegree ≤ m) (aux_sym_7610 : complexDef_637 x) :
    AuxNs1566.AuxNs5915 ((2 * A * m) ^ AuxNs1566.aux_sym_10288 B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ AuxNs1566.aux_sym_10288 B ∧ complexDef_349 N x x := by
  obtain ⟨aux_sym_3759, aux_sym_6804, hm0⟩ := (aux_sym_1422.J.aux_lem_4817 x).1 aux_sym_7610
  have h_step_54860 : x ∈ algebraicClosure ℚ ℂ := aux_lem_11870 aux_sym_3759 aux_sym_6804 x hm0
  have h_step_49406 := aux_lem_19066 aux_lem_2668 r t ht m x h_step_54860 hdx
  have hix := AuxNs2065.of_complex_lem_513 x h_step_54860
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, h_step_16038, hmN⟩ := finrank_le_of_intermediate_field_complex_lem hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) aux_sym_7610
  have aux_sym_1538 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := aux_le_lem_6915 hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact aux_sym_1538)
    (by rw [adjoin.finrank hix]; exact h_step_49406)
  exact ⟨of_complex_lem_176 hC hX, N, hN2, h_step_16038.trans hX, hmN⟩

end

end AuxNs1566.AuxNs4084

namespace AuxNs1566

theorem aux_lem_1761 (hW : aux_sym_5737) : AuxNs4084 := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy h_step_36138 aux_sym_3024 =>
    AuxNs1566.AuxNs4084.le_of_poly_complex_lem_5 A B hA hU r t ht m x y N hxa hya hdx hdy h_step_36138 aux_sym_3024, ?_⟩
  intro x _ hdx aux_sym_7610
  exact AuxNs1566.AuxNs4084.aux_decl_411 hW A B hA hU r t ht m x hdx aux_sym_7610

end AuxNs1566
