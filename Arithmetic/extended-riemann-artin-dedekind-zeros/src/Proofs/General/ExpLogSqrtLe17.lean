module
public import Proofs.Topology.FilterExpLogLe15

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs4777.ExpLogNs16

theorem log_sqrt_le_lem_16 (CP ϑ aux_sym_905 A' h₀ B : ℝ) (cG cS aux_sym_5078 : ℕ) (aux_sym_4395 : 0 < ϑ) (aux_sym_10452 : 12 ≤ aux_sym_905) (hh₀ : 2 * A' + 60 ≤ h₀)
    (h_step_36346 : 1000 * (⌈A'⌉₊ + ⌈aux_sym_905⌉₊ + cG + cS + 20) ≤ aux_sym_5078) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ T : ℝ, x ^ aux_sym_5078 ≤ T →
      1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ x ∧ 10 ^ 9 ≤ (n : ℝ) ^ 4 ∧
      2 * Real.log x ^ 3 / Real.log 2 ≤ n ∧ max CP 0 * Real.log x + 1 ≤ n ∧ |B| * Real.log x ≤ n ∧
      (cG : ℝ) + cS + 2 ≤ n ∧ 0 < T ∧ Real.log 5 ≤ Real.log T ∧
      T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 ∧ 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) ∧
      T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 ∧
      12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) ∧ T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 ∧
      x ^ aux_sym_905 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) ∧ ((n : ℝ) ^ 4) ^ 3 ≤ x ^ aux_sym_905 ∧
      2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) ∧
      ∀ η : ℝ, 0 < η → η ≤ x ^ (-h₀) →
        2 * x ^ (-(A' + 1)) + ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
          x ^ (-A') := by
  obtain ⟨aux_sym_5841, h5⟩ := FilterExpNs6.log_le_lem_463 ϑ aux_sym_4395 0 0 ((10 : ℝ) ^ 9)
  obtain ⟨aux_sym_9904, aux_sym_10106⟩ := FilterExpNs6.log_le_lem_463 ϑ aux_sym_4395 3 (2 / Real.log 2) 0
  obtain ⟨aux_sym_10289, h7⟩ := FilterExpNs6.log_le_lem_463 ϑ aux_sym_4395 1 (max CP 0) 1
  obtain ⟨aux_sym_7767, h_step_21241⟩ := FilterExpNs6.log_le_lem_463 ϑ aux_sym_4395 1 |B| 0
  obtain ⟨aux_sym_3272, h_step_256⟩ := FilterExpNs6.log_le_lem_463 ϑ aux_sym_4395 0 0 ((cG : ℝ) + cS + 2)
  obtain ⟨h_step_27080, h13⟩ := FilterExpNs6.log_le_lem_409 3 1 0
  obtain ⟨h_step_43707, h_step_24143⟩ := FilterExpNs6.log_le_lem_409 1 45000 0
  refine ⟨max (max (max 64 (Real.exp 1)) (max aux_sym_5841 aux_sym_9904)) (max (max aux_sym_10289 aux_sym_7767) (max aux_sym_3272 (max h_step_27080 h_step_43707))), ?_⟩
  intro x hx n hxn hnx T hT
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_step_504, hex⟩, aux_sym_5204, h_step_32709⟩, ⟨aux_sym_8366, h_step_22137⟩, h_step_2909, h_step_32328, h_step_21917⟩ := hx
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_step_13788 : 1 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hex
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1 aux_sym_4395.le).trans hxn
  have h_step_40561 : (n : ℝ) ≤ x := hnx.trans (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have aux_sym_1930 : (0 : ℝ) ≤ n := by linarith
  have aux_sym_8537 : (10 : ℝ) ^ 9 ≤ (n : ℝ) ^ 4 := by
    have := h5 x aux_sym_5204
    simp only [zero_mul, zero_add] at this
    exact (this.trans hxn).trans (le_self_pow₀ hn1 (by norm_num))
  have aux_sym_9517 : 2 * Real.log x ^ 3 / Real.log 2 ≤ n := by
    have := aux_sym_10106 x h_step_32709
    have e : 2 * Real.log x ^ 3 / Real.log 2 = 2 / Real.log 2 * Real.log x ^ 3 := by ring
    rw [e]; linarith
  have aux_sym_8646 : max CP 0 * Real.log x + 1 ≤ n := by
    have := h7 x aux_sym_8366; rw [pow_one] at this; linarith
  have aux_sym_8364 : |B| * Real.log x ≤ n := by
    have := h_step_21241 x h_step_22137; rw [pow_one] at this; linarith
  have aux_sym_3762 : (cG : ℝ) + cS + 2 ≤ n := by
    have := h_step_256 x h_step_2909
    simp only [zero_mul, zero_add] at this
    linarith
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le (pow_pos hx0 _) hT
  have h_step_39086 : (1000 : ℝ) * (⌈A'⌉₊ + ⌈aux_sym_905⌉₊ + cG + cS + 20) ≤ aux_sym_5078 := by exact_mod_cast h_step_36346
  have hA : A' ≤ (⌈A'⌉₊ : ℝ) := Nat.le_ceil A'
  have hAC : aux_sym_905 ≤ (⌈aux_sym_905⌉₊ : ℝ) := Nat.le_ceil aux_sym_905
  have h_step_37854 : (0 : ℝ) ≤ ⌈A'⌉₊ := Nat.cast_nonneg _
  have h_step_41509 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have h_step_42730 : (1000 : ℝ) * (⌈A'⌉₊ + 32) ≤ aux_sym_5078 := by linarith
  have h_step_45496 : aux_sym_905 + 20 ≤ (aux_sym_5078 : ℝ) * (1 / 1000) := by linarith
  have h_step_14262 : x ≤ T := (le_self_pow₀ hx1 (by omega : aux_sym_5078 ≠ 0)).trans hT
  have aux_sym_9572 : 1 ≤ T := by linarith
  have aux_sym_2429 : Real.log 5 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have aux_sym_8488 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) / 2 := by
    have q : x ^ 1 ≤ T ^ (1 / 4 : ℝ) :=
      FilterExpNs6.aux_le_lem_1974 (k := 1) hx1 hT (r := 1 / 4) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (-(1 / 2 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    rw [e]
    have h0 := Real.rpow_nonneg aux_sym_4786.le (-(3 / 4 : ℝ))
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ T ^ (1 / 4 : ℝ) by linarith) h0
    linarith
  have aux_sym_7299 : Real.log x ^ 3 ≤ x := by have := h13 x h_step_32328; linarith
  have hx3 : x ^ 3 ≤ T ^ (1 / 2000 : ℝ) :=
    FilterExpNs6.aux_le_lem_1974 (k := 3) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
  have aux_sym_5669 : 2 * n * Real.log x ^ 3 ≤ T ^ (1 / 2000 : ℝ) := by
    have h_step_17229 : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    have a1 : 2 * (n : ℝ) * Real.log x ^ 3 ≤ 2 * x * x := mul_le_mul (by linarith) aux_sym_7299 h_step_17229 (by linarith)
    have a2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ x by linarith) (sq_nonneg x)
    linarith
  have hz : x ≤ T ^ (1 / 2000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 2000 : ℝ) :=
      FilterExpNs6.aux_le_lem_1974 (k := 1) hx1 hT (r := 1 / 2000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyx : x ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 : x ^ 1 ≤ T ^ (1 / 1000 : ℝ) :=
      FilterExpNs6.aux_le_lem_1974 (k := 1) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
    rwa [pow_one] at h1
  have hyz : T ^ (1 / 2000 : ℝ) * T ^ (1 / 2000 : ℝ) = T ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have h_step_24203 : x ^ 32 ≤ T ^ (1 / 1000 : ℝ) :=
    FilterExpNs6.aux_le_lem_1974 (k := 32) hx1 hT (r := 1 / 1000) (by norm_num) (by push_cast; linarith)
  have aux_sym_4275 : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
    have h1 := h_step_24143 (T ^ (1 / 1000 : ℝ)) (h_step_21917.trans hyx)
    rw [pow_one, Real.log_rpow aux_sym_4786] at h1
    linarith
  have h_step_18057 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := by
    rw [← pow_mul]; exact pow_le_pow_left₀ aux_sym_1930 h_step_40561 _
  have h_step_36220 : 18 * x ^ 12 ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : x ≤ x ^ 20 := le_self_pow₀ hx1 (by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (show (18 : ℝ) ≤ x ^ 20 by linarith) (pow_nonneg hx0.le 12)
    have e : x ^ 12 * x ^ 20 = x ^ 32 := by ring
    linarith
  have h_step_18726 : 0 ≤ T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
  have aux_sym_908 : 2 * T ^ (1 / 2000 : ℝ) + ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) / 3 := by
    have := mul_le_mul_of_nonneg_right (show (36 : ℝ) ≤ T ^ (1 / 2000 : ℝ) by linarith) h_step_18726
    linarith
  have aux_sym_10143 : 12 * ((n : ℝ) ^ 4) ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by linarith
  have aux_sym_2175 : T ^ (1 / 1000 : ℝ) / 3 + 30 * Real.log T ≤ T / 4 := by
    have q : x ^ 1 ≤ T ^ (999 / 1000 : ℝ) :=
      FilterExpNs6.aux_le_lem_1974 (k := 1) hx1 hT (r := 999 / 1000) (by norm_num) (by push_cast; linarith)
    rw [pow_one] at q
    have e : T ^ (1 / 1000 : ℝ) * T ^ (999 / 1000 : ℝ) = T := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    have hy0 : 0 ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg aux_sym_4786.le _
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) ≤ T ^ (999 / 1000 : ℝ) by linarith) hy0
    linarith
  have hxa : 0 ≤ x ^ aux_sym_905 := Real.rpow_nonneg hx0.le _
  have aux_sym_679 : x ^ aux_sym_905 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ T ^ (1 / 1000 : ℝ) := by
    have a1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ aux_sym_1930 h_step_40561 4
    have a2 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ (2 * x) * (4 * x ^ 4) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have a3 : x ≤ x ^ 10 := le_self_pow₀ hx1 (by norm_num)
    have aux_sym_6438 := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ x ^ 10 by linarith) (pow_nonneg hx0.le 5)
    have aux_sym_6135 : ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) ≤ x ^ 15 := by linarith
    have h_step_6506 : x ^ (15 : ℝ) = x ^ (15 : ℕ) := by exact_mod_cast Real.rpow_natCast x 15
    calc x ^ aux_sym_905 * ((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4) = x ^ aux_sym_905 * (((n : ℝ) + 1) * (4 * (n : ℝ) ^ 4)) := by ring
      _ ≤ x ^ aux_sym_905 * x ^ 15 := mul_le_mul_of_nonneg_left aux_sym_6135 hxa
      _ = x ^ (aux_sym_905 + 15) := by rw [Real.rpow_add hx0, h_step_6506]
      _ ≤ T ^ (1 / 1000 : ℝ) := FilterExpNs6.aux_le_lem_2381 hx1 hT (by norm_num) (by linarith)
  have aux_sym_8011 : ((n : ℝ) ^ 4) ^ 3 ≤ x ^ aux_sym_905 := by
    have h_step_46467 : x ^ (12 : ℝ) = x ^ (12 : ℕ) := by exact_mod_cast Real.rpow_natCast x 12
    calc ((n : ℝ) ^ 4) ^ 3 ≤ x ^ 12 := h_step_18057
      _ = x ^ (12 : ℝ) := h_step_46467.symm
      _ ≤ x ^ aux_sym_905 := Real.rpow_le_rpow_of_exponent_le hx1 aux_sym_10452
  have hxi : 8 * x⁻¹ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ x by linarith) (inv_nonneg.2 hx0.le)
    rwa [mul_inv_cancel₀ hx0.ne'] at this
  have h_step_20906 : x ^ (-(1 : ℝ)) = x⁻¹ := Real.rpow_neg_one x
  have aux_sym_8674 : 2 * T ^ (-(3 / 4 : ℝ)) + T⁻¹ ≤ T ^ (-(7 / 10 : ℝ)) := by
    have hw := Real.rpow_nonneg aux_sym_4786.le (-(7 / 10 : ℝ))
    have e1 : T ^ (-(3 / 4 : ℝ)) = T ^ (-(7 / 10 : ℝ)) * T ^ (-(1 / 20 : ℝ)) := by
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    have e2 : T⁻¹ = T ^ (-(7 / 10 : ℝ)) * T ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add aux_sym_4786, ← Real.rpow_neg_one T]; norm_num
    have aux_sym_8407 : T ^ (-(1 / 20 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      FilterExpNs6.aux_le_lem_2778 hx1 hT (by norm_num) (by linarith)
    have aux_sym_6691 : T ^ (-(3 / 10 : ℝ)) ≤ x ^ (-(1 : ℝ)) :=
      FilterExpNs6.aux_le_lem_2778 hx1 hT (by norm_num) (by linarith)
    rw [h_step_20906] at aux_sym_8407 aux_sym_6691
    rw [e1, e2]
    have c1 := mul_le_mul_of_nonneg_left aux_sym_8407 hw
    have c2 := mul_le_mul_of_nonneg_left aux_sym_6691 hw
    have aux_sym_10146 := mul_le_mul_of_nonneg_left hxi hw
    linarith
  refine ⟨hx1, h_step_13788, hn1, h_step_40561, aux_sym_8537, aux_sym_9517, aux_sym_8646, aux_sym_8364, aux_sym_3762, aux_sym_4786, aux_sym_2429, aux_sym_8488, aux_sym_5669, aux_sym_4275, aux_sym_908, aux_sym_10143, aux_sym_2175, aux_sym_679, aux_sym_8011, aux_sym_8674, ?_⟩
  intro η hη h_step_49168
  have hP := Real.rpow_nonneg hx0.le (-A')
  have f1 : x ^ (-(A' + 1)) = x ^ (-A') * x⁻¹ := by
    rw [show -(A' + 1) = -A' + -1 by ring, Real.rpow_add hx0, h_step_20906]
  have hR := Real.rpow_nonneg hx0.le (-(A' + 30))
  have f2 : x ^ (24 : ℕ) * x ^ (-(A' + 30)) ≤ x ^ (-(A' + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have g1 : T ^ (-(3 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have g2 : T ^ (-((1 / 3 : ℝ) ^ 5)) ≤ x ^ (-(A' + 30)) :=
    FilterExpNs6.aux_le_lem_2778 hx1 hT (by positivity) (by norm_num; linarith)
  have aux_sym_8244 : Real.sqrt η ≤ x ^ (-(A' + 30)) := by
    have s1 : Real.sqrt (x ^ (-h₀)) = x ^ (-h₀ * (1 / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    calc Real.sqrt η ≤ Real.sqrt (x ^ (-h₀)) := Real.sqrt_le_sqrt h_step_49168
      _ = x ^ (-h₀ * (1 / 2)) := s1
      _ ≤ x ^ (-(A' + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_37485 : 0 ≤ T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η :=
    add_nonneg (add_nonneg (Real.rpow_nonneg aux_sym_4786.le _) (Real.rpow_nonneg aux_sym_4786.le _)) (Real.sqrt_nonneg _)
  have h_step_40613 : ((n : ℝ) ^ 4) ^ 6 ≤ x ^ (24 : ℕ) := by
    rw [← pow_mul]; exact pow_le_pow_left₀ aux_sym_1930 h_step_40561 _
  have h_step_16038 : ((n : ℝ) ^ 4) ^ 6 * (T ^ (-(3 / 4 : ℝ)) + T ^ (-((1 / 3 : ℝ) ^ 5)) + Real.sqrt η) ≤
      x ^ (24 : ℕ) * (3 * x ^ (-(A' + 30))) :=
    mul_le_mul h_step_40613 (by linarith) h_step_37485 (pow_nonneg hx0.le _)
  have aux_sym_10146 := mul_le_mul_of_nonneg_left hxi hP
  rw [f1] at f2 ⊢
  linarith

end aux_sym_10207.AuxNs4777.ExpLogNs16
