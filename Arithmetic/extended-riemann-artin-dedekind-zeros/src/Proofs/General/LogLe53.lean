module

public import Proofs.General.AuxLeLemmas196

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs2327

open aux_sym_10207 aux_sym_10207.AuxNs214

theorem aux_le_lem_1200 {x a c : ℝ} (hx : 1 ≤ x) (h : a + 7 ≤ c) : x ^ a * x ^ 7 ≤ x ^ c := by
  have hx0 : 0 < x := by linarith
  have e : x ^ a * x ^ 7 = x ^ (a + 7) := by
    rw [Real.rpow_add hx0]
    congr 1
    exact_mod_cast (Real.rpow_natCast x 7).symm
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hx h

theorem aux_eq_lem_712 {x c : ℝ} (hx : 0 ≤ x) : x ^ (100 * c) = (x ^ c) ^ 100 := by
  rw [mul_comm, Real.rpow_mul hx]
  exact_mod_cast Real.rpow_natCast (x ^ c) 100

theorem aux_le_lem_6829 {x B n : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) (aux_sym_1930 : 0 ≤ n) (hn : n ≤ x ^ (9 / 10 : ℝ))
    (hxB : (B + 1) ^ 5 ≤ x) : B * n ^ 2 ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : n ^ 2 ≤ x ^ (9 / 5 : ℝ) := by
    have h := pow_le_pow_left₀ aux_sym_1930 hn 2
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num at h
    exact h
  have h2 : B + 1 ≤ x ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hxB (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rw [← Real.rpow_natCast_mul (by positivity)] at h
    norm_num at h
    exact h
  have h3 : x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_add hx0]
    norm_num
  have h4 : 0 ≤ x ^ (9 / 5 : ℝ) := by positivity
  rw [← h3]
  calc B * n ^ 2 ≤ B * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_left h1 hB
    _ ≤ x ^ (1 / 5 : ℝ) * x ^ (9 / 5 : ℝ) := mul_le_mul_of_nonneg_right (by linarith) h4

theorem log_le_lem_190 {K h W lq x n c₁ β₀ C δ' : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hβ₀ : 0 < β₀) (h_step_10314 : β₀ ≤ 1 / 100) (hW : K * (c₁ ^ 2 * n / (4 * β₀)) ≤ W)
    (hlq : x ^ 2 ≤ lq) (aux_sym_5513 : 0 ≤ δ') (key : |C| * n ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2) :
    0 ≤ h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) := by
  have h_step_44688 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_step_46531 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h_step_31351 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h_step_24191 : 25 * (c₁ ^ 2 * n) ≤ c₁ ^ 2 * n / (4 * β₀) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ c₁ ^ 2 * n := by positivity
    nlinarith
  have a1 : K * (25 * (c₁ ^ 2 * n)) ≤ W := le_trans (mul_le_mul_of_nonneg_left h_step_24191 hK) hW
  have a2 : 0 ≤ K * (25 * (c₁ ^ 2 * n)) := by positivity
  have t1 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * lq := by
    have h_step_30850 : 0 ≤ W := le_trans a2 a1
    calc h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * x ^ 2 := by gcongr
      _ ≤ h * W * lq := by gcongr
  have hb : -(|C| * Real.log n) ≤ C * Real.log n + δ' * Real.log x := by
    have e1 := neg_abs_le C
    have e2 : -|C| * Real.log n ≤ C * Real.log n := mul_le_mul_of_nonneg_right e1 h_step_46531
    have aux_sym_7858 := mul_nonneg aux_sym_5513 h_step_44688
    linarith
  have hc : |C| * n * Real.log n ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have : |C| * n * Real.log n ≤ |C| * n * n := by
      apply mul_le_mul_of_nonneg_left h_step_31351
      have := abs_nonneg C
      positivity
    have e : |C| * n * n = |C| * n ^ 2 := by ring
    linarith
  have aux_sym_1323 : K * h * n ^ 2 * (-(|C| * Real.log n)) ≤ K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have aux_sym_1492 : K * h * n * (|C| * n * Real.log n) ≤ K * h * n * (25 * c₁ ^ 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have e1 : K * h * n ^ 2 * (-(|C| * Real.log n)) = -(K * h * n * (|C| * n * Real.log n)) := by ring
  have e2 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 = K * h * n * (25 * c₁ ^ 2 * x ^ 2) := by ring
  linarith

theorem log_le_lem_634 {K P h W lq x n aux_sym_7829 C δ δ' : ℝ} (hK : 0 ≤ K) (hKP : K ≤ P) (hh : 0 ≤ h)
    (hn : 1 ≤ n) (hnx : n ≤ x) (h_step_30850 : 0 ≤ W) (hW : W ≤ K * n) (h_step_49658 : 0 ≤ lq)
    (hlq : lq ≤ 2 * x ^ 2 + aux_sym_7829 * n + Real.log x ^ 3) (aux_sym_7610 : 0 ≤ aux_sym_7829) (aux_sym_6898 : 0 ≤ δ') (aux_sym_5513 : δ' ≤ δ) :
    h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤
      h * (P * x ^ 4) * (3 + aux_sym_7829 + |C| + δ) := by
  have hx1 : 1 ≤ x := le_trans hn hnx
  have hx0 : 0 < x := by linarith
  have h_step_44688 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_51966 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h_step_46531 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h_step_31351 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h_step_12648 : lq ≤ (3 + aux_sym_7829) * x ^ 3 := by
    have a1 : Real.log x ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ h_step_44688 h_step_51966 3
    have a2 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
    have a3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
    have aux_sym_6438 : aux_sym_7829 * n ≤ aux_sym_7829 * x ^ 3 := mul_le_mul_of_nonneg_left (le_trans hnx a3) aux_sym_7610
    have e : (3 + aux_sym_7829) * x ^ 3 = 3 * x ^ 3 + aux_sym_7829 * x ^ 3 := by ring
    linarith
  have h_step_18222 : W ≤ P * x := le_trans hW (mul_le_mul hKP hnx (by linarith) (by linarith))
  have t1 : h * W * lq ≤ h * (P * x) * ((3 + aux_sym_7829) * x ^ 3) := by
    have : W * lq ≤ (P * x) * ((3 + aux_sym_7829) * x ^ 3) := mul_le_mul h_step_18222 h_step_12648 h_step_49658 (by nlinarith)
    have e1 : h * W * lq = h * (W * lq) := by ring
    have e2 : h * (P * x) * ((3 + aux_sym_7829) * x ^ 3) = h * ((P * x) * ((3 + aux_sym_7829) * x ^ 3)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hh
  have hb : C * Real.log n + δ' * Real.log x ≤ (|C| + δ) * x := by
    have a1 : C * Real.log n ≤ |C| * x := by
      have aux_sym_8407 : C * Real.log n ≤ |C| * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self C) h_step_46531
      have aux_sym_6691 : |C| * Real.log n ≤ |C| * x :=
        mul_le_mul_of_nonneg_left (le_trans h_step_31351 hnx) (abs_nonneg C)
      linarith
    have a2 : δ' * Real.log x ≤ δ * x := mul_le_mul aux_sym_5513 h_step_51966 h_step_44688 (le_trans aux_sym_6898 aux_sym_5513)
    have e : (|C| + δ) * x = |C| * x + δ * x := by ring
    linarith
  have h_step_21385 : K * n ^ 2 ≤ P * x ^ 2 :=
    mul_le_mul hKP (pow_le_pow_left₀ (by linarith) hnx 2) (by positivity) (by linarith)
  have h_step_37224 : 0 ≤ (|C| + δ) * x := by
    have := abs_nonneg C
    have := le_trans aux_sym_6898 aux_sym_5513
    positivity
  have t2 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ P * h * x ^ 2 * ((|C| + δ) * x) := by
    have a1 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ K * h * n ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have a2 : K * n ^ 2 * ((|C| + δ) * x) ≤ P * x ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_right h_step_21385 h_step_37224
    have a3 : h * (K * n ^ 2 * ((|C| + δ) * x)) ≤ h * (P * x ^ 2 * ((|C| + δ) * x)) :=
      mul_le_mul_of_nonneg_left a2 hh
    have e1 : K * h * n ^ 2 * ((|C| + δ) * x) = h * (K * n ^ 2 * ((|C| + δ) * x)) := by ring
    have e2 : P * h * x ^ 2 * ((|C| + δ) * x) = h * (P * x ^ 2 * ((|C| + δ) * x)) := by ring
    linarith
  have aux_sym_9222 : P * h * x ^ 2 * ((|C| + δ) * x) ≤ P * h * x ^ 4 * (|C| + δ) := by
    have h_step_33420 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hP0 : 0 ≤ P := le_trans hK hKP
    have h_step_41877 : 0 ≤ |C| + δ := by
      have := abs_nonneg C
      have := le_trans aux_sym_6898 aux_sym_5513
      positivity
    have e1 : P * h * x ^ 2 * ((|C| + δ) * x) = (P * h * (|C| + δ)) * x ^ 3 := by ring
    have e2 : P * h * x ^ 4 * (|C| + δ) = (P * h * (|C| + δ)) * x ^ 4 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h_step_33420 (by positivity)
  have e : h * (P * x ^ 4) * (3 + aux_sym_7829 + |C| + δ) =
      h * (P * x) * ((3 + aux_sym_7829) * x ^ 3) + P * h * x ^ 4 * (|C| + δ) := by ring
  linarith

theorem aux_le_lem_5243 {N n M : ℕ} (hK : 1 ≤ ((N * n * M : ℕ) : ℝ)) :
    0 < (aux_sym_2818 N n M : ℝ) ∧ (aux_sym_2818 N n M : ℝ) ≤ 1 ∧ 1 / (aux_sym_2818 N n M : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
  have ha : (aux_sym_2818 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold aux_sym_2818
    exact Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [ha]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num), ?_⟩
  rw [Real.rpow_neg (by linarith), one_div, inv_inv]
  have h := Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rwa [Real.rpow_one] at h

theorem aux_le_lem_1921 (d n : ℕ) : (auxDef_741 d n : ℝ) ≤ 3000 * d * n ^ 2 := by
  have h1 : aux_sym_74 n * (aux_sym_74 n + 1) / 2 + (aux_sym_74 n + 1) * n ≤ 3000 * n ^ 2 := by
    unfold aux_sym_74
    have := Nat.div_le_self (50 * n * (50 * n + 1)) 2
    have := Nat.le_self_pow (two_ne_zero) n
    nlinarith
  have h2 : auxDef_741 d n ≤ d * (3000 * n ^ 2) := Nat.mul_le_mul_left d h1
  have h3 : (auxDef_741 d n : ℝ) ≤ ((d * (3000 * n ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  exact h3.trans (le_of_eq (by ring))

theorem aux_le_lem_346 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) : (aux_sym_3966 A x : ℝ) ≤ (4 * A + 25) * x := by
  have g1 := aux_le_lem_10571 hA hx
  have g2 : Real.logb 2 x ≤ 2 * x := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    nlinarith
  have aux_sym_8244 : (2 * A + 7) * Real.logb 2 x ≤ (2 * A + 7) * (2 * x) :=
    mul_le_mul_of_nonneg_left g2 (by linarith)
  nlinarith

theorem aux_le_lem_4385 {A x S : ℝ} {n : ℕ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hS : x ^ (2 * A + 7) ≤ S)
    (h_step_33263 : 32 ≤ S) (hn : 1 ≤ (n : ℝ)) : (2 : ℝ) ^ aux_sym_3966 A x / (64 * n) ≤ S ^ 2 := by
  have g1 := aux_le_lem_9386 hA hx
  rw [div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ aux_sym_3966 A x ≤ 2 ^ 11 * S := by linarith
  have h2 : 2 ^ 11 * S ≤ 64 * S ^ 2 := by nlinarith
  have h3 : 64 * S ^ 2 ≤ S ^ 2 * (64 * n) := by nlinarith [sq_nonneg S]
  linarith

theorem aux_le_lem_7260 {d n : ℕ} {a aux_sym_8132 S h ν aux_sym_2428 eL x P aux_sym_10280 A : ℝ} (hd : 1 ≤ (d : ℝ))
    (hn : 1 ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) (hx : 1 ≤ x) (hxS : x ≤ S) (hPx : P * x ^ 7 ≤ S)
    (hP : 1 ≤ P) (ha0 : 0 < a) (aux_sym_4153 : a ≤ 1) (h_step_25762 : 1 / a ≤ P) (h_step_52406 : 0 ≤ aux_sym_8132)
    (h_step_36950 : aux_sym_8132 ≤ h * (P * x ^ 4) * aux_sym_10280) (aux_sym_4735 : 0 ≤ aux_sym_10280) (hh : 1 ≤ h) (h_step_12390 : 0 ≤ ν)
    (hν : ν ^ 2 ≤ 2000 * d * n ^ 4) (h_step_1559 : 0 ≤ eL) (h_step_26331 : eL ≤ 1) (hA : 0 ≤ A)
    (hE : 3000 * d * aux_sym_10280 + |aux_sym_2428| * (4000 * d + 50) + 2 * |aux_sym_2428| + 3 + (4 * A + 25) ≤ x) :
    logDef_116 d n a aux_sym_8132 S h ν aux_sym_2428 eL + aux_sym_3966 A x * S ^ 46 ≤ h * S ^ 48 := by
  have hS1 : 1 ≤ S := le_trans hx hxS
  have hS0 : 0 ≤ S := by linarith
  have aux_sym_8602 : 0 ≤ h := by linarith
  have hP0 : 0 ≤ P := by linarith
  have h_step_7749 : P * x ^ 6 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have h_step_17157 : P * x ^ 4 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have h_step_32314 : P ≤ S := le_trans (le_mul_of_one_le_right hP0 (one_le_pow₀ hx)) hPx
  have h_step_45833 : 0 ≤ S ^ 47 := by positivity
  have p1 : (auxDef_741 d n : ℝ) * (a * aux_sym_8132) ≤ 3000 * d * aux_sym_10280 * h * S ^ 47 := by
    have a1 : a * aux_sym_8132 ≤ aux_sym_8132 := mul_le_of_le_one_left h_step_52406 aux_sym_4153
    have a2 : 0 ≤ a * aux_sym_8132 := mul_nonneg ha0.le h_step_52406
    have a0 : (auxDef_741 d n : ℝ) ≤ 3000 * d * x ^ 2 := by
      have aux_sym_8407 := aux_le_lem_1921 d n
      have aux_sym_6691 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hnx 2
      have aux_sym_5404 : 3000 * (d : ℝ) * n ^ 2 ≤ 3000 * d * x ^ 2 :=
        mul_le_mul_of_nonneg_left aux_sym_6691 (by positivity)
      linarith
    have a3 : (auxDef_741 d n : ℝ) * (a * aux_sym_8132) ≤ 3000 * d * x ^ 2 * (h * (P * x ^ 4) * aux_sym_10280) :=
      mul_le_mul a0 (le_trans a1 h_step_36950) a2 (by positivity)
    have aux_sym_6438 : P * x ^ 6 ≤ S ^ 47 := le_trans h_step_7749 (le_self_pow₀ hS1 (by norm_num))
    have aux_sym_6135 : 3000 * d * x ^ 2 * (h * (P * x ^ 4) * aux_sym_10280) = (3000 * d * aux_sym_10280 * h) * (P * x ^ 6) := by ring
    have aux_sym_1912 : (3000 * d * aux_sym_10280 * h) * (P * x ^ 6) ≤ (3000 * d * aux_sym_10280 * h) * S ^ 47 :=
      mul_le_mul_of_nonneg_left aux_sym_6438 (by positivity)
    linarith
  have p2 : S ^ 30 + S ^ 31 + S ^ 40 ≤ 3 * (h * S ^ 47) := by
    have aux_sym_8407 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have aux_sym_6691 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have aux_sym_5404 : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have aux_sym_9087 : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_step_45833 hh
    linarith
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ (4000 * d + 50) * x ^ 4 := by
    have c1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by linarith) hnx 4
    have c2 : 1 ≤ x ^ 4 := one_le_pow₀ hx
    have aux_sym_10146 : (ν + 3 * eL + 2) ^ 2 ≤ (ν + 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have aux_sym_10046 : (ν + 5) ^ 2 ≤ 2 * ν ^ 2 + 50 := by nlinarith [sq_nonneg (ν - 5)]
    have aux_sym_4544 : 2000 * (d : ℝ) * n ^ 4 ≤ 2000 * d * x ^ 4 := mul_le_mul_of_nonneg_left c1 (by positivity)
    have e : (4000 * (d : ℝ) + 50) * x ^ 4 = 2 * (2000 * d * x ^ 4) + 50 * x ^ 4 := by ring
    linarith
  have hy1 : 1 ≤ 2 * h * S ^ 5 / a := by
    rw [le_div_iff₀ ha0]
    have : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le hh this
    linarith
  have h_step_37485 : 0 ≤ h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) := by
    have := Real.log_nonneg hy1
    positivity
  have h_step_46259 : h / a ≤ h * P := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_step_25762 aux_sym_8602
  have h_step_42392 : h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤
      (4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47) := by
    have c2 : h / a * (ν + 3 * eL + 2) ^ 2 ≤ h * P * ((4000 * d + 50) * x ^ 4) :=
      mul_le_mul h_step_46259 hq (by positivity) (by positivity)
    have aux_sym_10146 : P * x ^ 4 ≤ S ^ 47 := le_trans h_step_17157 (le_self_pow₀ hS1 (by norm_num))
    have h_step_38829 : h * P * ((4000 * d + 50) * x ^ 4) ≤ (4000 * d + 50) * (h * S ^ 47) := by
      have e : h * P * ((4000 * d + 50) * x ^ 4) = ((4000 * d + 50) * h) * (P * x ^ 4) := by ring
      have e' : (4000 * (d : ℝ) + 50) * (h * S ^ 47) = ((4000 * d + 50) * h) * S ^ 47 := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left aux_sym_10146 (by positivity)
    have aux_sym_10046 : Real.log (2 * h * S ^ 5 / a) ≤ 2 * h * S ^ 5 * P := by
      have l1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * h * S ^ 5 / a)
      have e : 2 * h * S ^ 5 / a = 2 * h * S ^ 5 * (1 / a) := by ring
      have aux_sym_1247 : 2 * h * S ^ 5 * (1 / a) ≤ 2 * h * S ^ 5 * P :=
        mul_le_mul_of_nonneg_left h_step_25762 (by positivity)
      linarith
    have aux_sym_4544 : S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤ S ^ 5 * (2 * h * S ^ 5 * P) :=
      mul_le_mul_of_nonneg_left aux_sym_10046 (by positivity)
    have aux_sym_6327 : S ^ 10 * P ≤ S ^ 47 := by
      have l1 : S ^ 10 * P ≤ S ^ 10 * S := mul_le_mul_of_nonneg_left h_step_32314 (by positivity)
      have e : S ^ 10 * S = S ^ 11 := by ring
      have aux_sym_1247 : S ^ 11 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    have aux_sym_6317 : S ^ 5 * (2 * h * S ^ 5 * P) = (2 * h) * (S ^ 10 * P) := by ring
    have aux_sym_4986 : (2 * h) * (S ^ 10 * P) ≤ (2 * h) * S ^ 47 := mul_le_mul_of_nonneg_left aux_sym_6327 (by positivity)
    have e2 : 2 * (h * S ^ 47) = (2 * h) * S ^ 47 := by ring
    linarith
  have aux_sym_838 : aux_sym_2428 * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) ≤
      |aux_sym_2428| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self aux_sym_2428) h_step_37485)
      (mul_le_mul_of_nonneg_left h_step_42392 (abs_nonneg _))
  have aux_sym_2364 : (aux_sym_3966 A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * (h * S ^ 47) := by
    have aux_sym_8244 := aux_le_lem_346 hA hx
    have aux_sym_10718 : x * S ^ 46 ≤ h * S ^ 47 := by
      have l1 : x * S ^ 46 ≤ S * S ^ 46 := mul_le_mul_of_nonneg_right hxS (by positivity)
      have e : S * S ^ 46 = S ^ 47 := by ring
      have aux_sym_1247 : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_step_45833 hh
      linarith
    have l1 : (aux_sym_3966 A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * x * S ^ 46 :=
      mul_le_mul_of_nonneg_right aux_sym_8244 (by positivity)
    have e : (4 * A + 25) * x * S ^ 46 = (4 * A + 25) * (x * S ^ 46) := by ring
    have aux_sym_1247 : (4 * A + 25) * (x * S ^ 46) ≤ (4 * A + 25) * (h * S ^ 47) :=
      mul_le_mul_of_nonneg_left aux_sym_10718 (by linarith)
    linarith
  have aux_sym_7699 : logDef_116 d n a aux_sym_8132 S h ν aux_sym_2428 eL = auxDef_741 d n * (a * aux_sym_8132) + S ^ 30 + S ^ 31 +
      aux_sym_2428 * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) + S ^ 40 := rfl
  have aux_sym_5370 : 3000 * d * aux_sym_10280 * h * S ^ 47 + 3 * (h * S ^ 47) +
      |aux_sym_2428| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) + (4 * A + 25) * (h * S ^ 47) =
      (3000 * d * aux_sym_10280 + |aux_sym_2428| * (4000 * d + 50) + 2 * |aux_sym_2428| + 3 + (4 * A + 25)) * (h * S ^ 47) := by ring
  have l1 : (3000 * d * aux_sym_10280 + |aux_sym_2428| * (4000 * d + 50) + 2 * |aux_sym_2428| + 3 + (4 * A + 25)) * (h * S ^ 47) ≤
      S * (h * S ^ 47) := mul_le_mul_of_nonneg_right (le_trans hE hxS) (by positivity)
  have e2 : S * (h * S ^ 47) = h * S ^ 48 := by ring
  rw [aux_sym_7699]
  linarith

end aux_sym_10207.AuxNs214.AuxNs2327
