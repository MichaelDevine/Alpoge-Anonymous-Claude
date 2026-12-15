module

public import Proofs.CoreArithmetic.ArtinGaloisNs1000LogLe1046

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000

open ArtinDedekindLSeries ArtinDedekindLSeries.ArtinGaloisNs38

theorem core_arithmetic_le_lem_860 {x a c : ℝ} (hx : 1 ≤ x) (h : a + 7 ≤ c) : x ^ a * x ^ 7 ≤ x ^ c := by
  have hx0 : 0 < x := by linarith
  have e : x ^ a * x ^ 7 = x ^ (a + 7) := by
    rw [Real.rpow_add hx0]
    congr 1
    exact_mod_cast (Real.rpow_natCast x 7).symm
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hx h

theorem core_arithmetic_le_lem_330 {x c : ℝ} (hx : 0 ≤ x) : x ^ (100 * c) = (x ^ c) ^ 100 := by
  rw [mul_comm, Real.rpow_mul hx]
  exact_mod_cast Real.rpow_natCast (x ^ c) 100

theorem core_arithmetic_le_lem_4426 {x B n : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) (core_arithmetic_le_lem_1142 : 0 ≤ n) (hn : n ≤ x ^ (9 / 10 : ℝ))
    (hxB : (B + 1) ^ 5 ≤ x) : B * n ^ 2 ≤ x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have h1 : n ^ 2 ≤ x ^ (9 / 5 : ℝ) := by
    have h := pow_le_pow_left₀ core_arithmetic_le_lem_1142 hn 2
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

theorem log_le_of_abs_lem_6 {K h W lq x n c₁ β₀ C δ' : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hn : 1 ≤ n)
    (hx : 1 ≤ x) (hβ₀ : 0 < β₀) (h_step_hyp_11720 : β₀ ≤ 1 / 100) (hW : K * (c₁ ^ 2 * n / (4 * β₀)) ≤ W)
    (hlq : x ^ 2 ≤ lq) (prop_fld_1140 : 0 ≤ δ') (key : |C| * n ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2) :
    0 ≤ h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) := by
  have h_log_lt_hyp_58 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h_log_le_hyp_1000 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h_card_le_hyp_258 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h_le_hyp_6742 : 25 * (c₁ ^ 2 * n) ≤ c₁ ^ 2 * n / (4 * β₀) := by
    rw [le_div_iff₀ (by positivity)]
    have : 0 ≤ c₁ ^ 2 * n := by positivity
    nlinarith
  have a1 : K * (25 * (c₁ ^ 2 * n)) ≤ W := le_trans (mul_le_mul_of_nonneg_left h_le_hyp_6742 hK) hW
  have a2 : 0 ≤ K * (25 * (c₁ ^ 2 * n)) := by positivity
  have t1 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * lq := by
    have h_prod_ne_zero_hyp_6 : 0 ≤ W := le_trans a2 a1
    calc h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 ≤ h * W * x ^ 2 := by gcongr
      _ ≤ h * W * lq := by gcongr
  have hb : -(|C| * Real.log n) ≤ C * Real.log n + δ' * Real.log x := by
    have e1 := neg_abs_le C
    have e2 : -|C| * Real.log n ≤ C * Real.log n := mul_le_mul_of_nonneg_right e1 h_log_le_hyp_1000
    have matrix_linear_eq_lem_9940 := mul_nonneg prop_fld_1140 h_log_lt_hyp_58
    linarith
  have hc : |C| * n * Real.log n ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have : |C| * n * Real.log n ≤ |C| * n * n := by
      apply mul_le_mul_of_nonneg_left h_card_le_hyp_258
      have := abs_nonneg C
      positivity
    have e : |C| * n * n = |C| * n ^ 2 := by ring
    linarith
  have witt_subspace_eq_lem_336 : K * h * n ^ 2 * (-(|C| * Real.log n)) ≤ K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) :=
    mul_le_mul_of_nonneg_left hb (by positivity)
  have core_arithmetic_exists_lem_182 : K * h * n * (|C| * n * Real.log n) ≤ K * h * n * (25 * c₁ ^ 2 * x ^ 2) :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have e1 : K * h * n ^ 2 * (-(|C| * Real.log n)) = -(K * h * n * (|C| * n * Real.log n)) := by ring
  have e2 : h * (K * (25 * (c₁ ^ 2 * n))) * x ^ 2 = K * h * n * (25 * c₁ ^ 2 * x ^ 2) := by ring
  linarith

theorem log_abs_le_lem_150 {K P h W lq x n val_mem_lem_58 C δ δ' : ℝ} (hK : 0 ≤ K) (hKP : K ≤ P) (hh : 0 ≤ h)
    (hn : 1 ≤ n) (hnx : n ≤ x) (h_prod_ne_zero_hyp_6 : 0 ≤ W) (hW : W ≤ K * n) (h_log_lt_hyp_62 : 0 ≤ lq)
    (hlq : lq ≤ 2 * x ^ 2 + val_mem_lem_58 * n + Real.log x ^ 3) (abs_eq_lem_1044 : 0 ≤ val_mem_lem_58) (val_fld_4130 : 0 ≤ δ') (prop_fld_1140 : δ' ≤ δ) :
    h * W * lq + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤
      h * (P * x ^ 4) * (3 + val_mem_lem_58 + |C| + δ) := by
  have hx1 : 1 ≤ x := le_trans hn hnx
  have hx0 : 0 < x := by linarith
  have h_log_lt_hyp_58 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_hyp_534 : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have h_log_le_hyp_1000 : 0 ≤ Real.log n := Real.log_nonneg hn
  have h_card_le_hyp_258 : Real.log n ≤ n := by linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)]
  have h_step_hyp_14350 : lq ≤ (3 + val_mem_lem_58) * x ^ 3 := by
    have a1 : Real.log x ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ h_log_lt_hyp_58 h_log_hyp_534 3
    have a2 : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ hx1 (by norm_num)
    have a3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
    have polynomial_rings_le_lem_1128 : val_mem_lem_58 * n ≤ val_mem_lem_58 * x ^ 3 := mul_le_mul_of_nonneg_left (le_trans hnx a3) abs_eq_lem_1044
    have e : (3 + val_mem_lem_58) * x ^ 3 = 3 * x ^ 3 + val_mem_lem_58 * x ^ 3 := by ring
    linarith
  have h_step_hyp_20602 : W ≤ P * x := le_trans hW (mul_le_mul hKP hnx (by linarith) (by linarith))
  have t1 : h * W * lq ≤ h * (P * x) * ((3 + val_mem_lem_58) * x ^ 3) := by
    have : W * lq ≤ (P * x) * ((3 + val_mem_lem_58) * x ^ 3) := mul_le_mul h_step_hyp_20602 h_step_hyp_14350 h_log_lt_hyp_62 (by nlinarith)
    have e1 : h * W * lq = h * (W * lq) := by ring
    have e2 : h * (P * x) * ((3 + val_mem_lem_58) * x ^ 3) = h * ((P * x) * ((3 + val_mem_lem_58) * x ^ 3)) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hh
  have hb : C * Real.log n + δ' * Real.log x ≤ (|C| + δ) * x := by
    have a1 : C * Real.log n ≤ |C| * x := by
      have mvpoly_poly_eq_lem_1986 : C * Real.log n ≤ |C| * Real.log n := mul_le_mul_of_nonneg_right (le_abs_self C) h_log_le_hyp_1000
      have polynomial_rings_eq_lem_4406 : |C| * Real.log n ≤ |C| * x :=
        mul_le_mul_of_nonneg_left (le_trans h_card_le_hyp_258 hnx) (abs_nonneg C)
      linarith
    have a2 : δ' * Real.log x ≤ δ * x := mul_le_mul prop_fld_1140 h_log_hyp_534 h_log_lt_hyp_58 (le_trans val_fld_4130 prop_fld_1140)
    have e : (|C| + δ) * x = |C| * x + δ * x := by ring
    linarith
  have h_ideal_norm_ideal_ne_zero_hyp_6 : K * n ^ 2 ≤ P * x ^ 2 :=
    mul_le_mul hKP (pow_le_pow_left₀ (by linarith) hnx 2) (by positivity) (by linarith)
  have h_eq_hyp_6460 : 0 ≤ (|C| + δ) * x := by
    have := abs_nonneg C
    have := le_trans val_fld_4130 prop_fld_1140
    positivity
  have t2 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ P * h * x ^ 2 * ((|C| + δ) * x) := by
    have a1 : K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x) ≤ K * h * n ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    have a2 : K * n ^ 2 * ((|C| + δ) * x) ≤ P * x ^ 2 * ((|C| + δ) * x) :=
      mul_le_mul_of_nonneg_right h_ideal_norm_ideal_ne_zero_hyp_6 h_eq_hyp_6460
    have a3 : h * (K * n ^ 2 * ((|C| + δ) * x)) ≤ h * (P * x ^ 2 * ((|C| + δ) * x)) :=
      mul_le_mul_of_nonneg_left a2 hh
    have e1 : K * h * n ^ 2 * ((|C| + δ) * x) = h * (K * n ^ 2 * ((|C| + δ) * x)) := by ring
    have e2 : P * h * x ^ 2 * ((|C| + δ) * x) = h * (P * x ^ 2 * ((|C| + δ) * x)) := by ring
    linarith
  have matrix_linear_le_lem_2088 : P * h * x ^ 2 * ((|C| + δ) * x) ≤ P * h * x ^ 4 * (|C| + δ) := by
    have h_le_hyp_9386 : x ^ 3 ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have hP0 : 0 ≤ P := le_trans hK hKP
    have h_eq_hyp_7304 : 0 ≤ |C| + δ := by
      have := abs_nonneg C
      have := le_trans val_fld_4130 prop_fld_1140
      positivity
    have e1 : P * h * x ^ 2 * ((|C| + δ) * x) = (P * h * (|C| + δ)) * x ^ 3 := by ring
    have e2 : P * h * x ^ 4 * (|C| + δ) = (P * h * (|C| + δ)) * x ^ 4 := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h_le_hyp_9386 (by positivity)
  have e : h * (P * x ^ 4) * (3 + val_mem_lem_58 + |C| + δ) =
      h * (P * x) * ((3 + val_mem_lem_58) * x ^ 3) + P * h * x ^ 4 * (|C| + δ) := by ring
  linarith

theorem core_arithmetic_le_lem_3428 {N n M : ℕ} (hK : 1 ≤ ((N * n * M : ℕ) : ℝ)) :
    0 < (card_le_lem_296 N n M : ℝ) ∧ (card_le_lem_296 N n M : ℝ) ≤ 1 ∧ 1 / (card_le_lem_296 N n M : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
  have ha : (card_le_lem_296 N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold card_le_lem_296
    exact Real.coe_toNNReal _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [ha]
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, Real.rpow_le_one_of_one_le_of_nonpos hK (by norm_num), ?_⟩
  rw [Real.rpow_neg (by linarith), one_div, inv_inv]
  have h := Real.rpow_le_rpow_of_exponent_le hK (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rwa [Real.rpow_one] at h

theorem core_arithmetic_le_lem_1332 (d n : ℕ) : (artinGaloisDef_126 d n : ℝ) ≤ 3000 * d * n ^ 2 := by
  have h1 : core_arithmetic_le_lem_14 n * (core_arithmetic_le_lem_14 n + 1) / 2 + (core_arithmetic_le_lem_14 n + 1) * n ≤ 3000 * n ^ 2 := by
    unfold core_arithmetic_le_lem_14
    have := Nat.div_le_self (50 * n * (50 * n + 1)) 2
    have := Nat.le_self_pow (two_ne_zero) n
    nlinarith
  have h2 : artinGaloisDef_126 d n ≤ d * (3000 * n ^ 2) := Nat.mul_le_mul_left d h1
  have h3 : (artinGaloisDef_126 d n : ℝ) ≤ ((d * (3000 * n ^ 2) : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at h3
  exact h3.trans (le_of_eq (by ring))

theorem core_arithmetic_le_lem_276 {A x : ℝ} (hA : 0 ≤ A) (hx : 1 ≤ x) : (combinatoricsGraphDef_260 A x : ℝ) ≤ (4 * A + 25) * x := by
  have g1 := log_le_lem_1620 hA hx
  have g2 : Real.logb 2 x ≤ 2 * x := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have h1 := Real.log_two_gt_d9
    have h2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < x)
    nlinarith
  have coreArithmeticDef_2204 : (2 * A + 7) * Real.logb 2 x ≤ (2 * A + 7) * (2 * x) :=
    mul_le_mul_of_nonneg_left g2 (by linarith)
  nlinarith

theorem core_arithmetic_le_lem_2890 {A x S : ℝ} {n : ℕ} (hA : 0 ≤ A) (hx : 1 ≤ x) (hS : x ^ (2 * A + 7) ≤ S)
    (h_le_hyp_9334 : 32 ≤ S) (hn : 1 ≤ (n : ℝ)) : (2 : ℝ) ^ combinatoricsGraphDef_260 A x / (64 * n) ≤ S ^ 2 := by
  have g1 := core_arithmetic_le_lem_5962 hA hx
  rw [div_le_iff₀ (by positivity)]
  have h1 : (2 : ℝ) ^ combinatoricsGraphDef_260 A x ≤ 2 ^ 11 * S := by linarith
  have h2 : 2 ^ 11 * S ≤ 64 * S ^ 2 := by nlinarith
  have h3 : 64 * S ^ 2 ≤ S ^ 2 * (64 * n) := by nlinarith [sq_nonneg S]
  linarith

theorem core_arithmetic_prop_of_abs_lem_36 {d n : ℕ} {a PolynomialRingsStruct336 S h ν CoreArithmeticNs966 eL x P CoreArithmeticNs3744 A : ℝ} (hd : 1 ≤ (d : ℝ))
    (hn : 1 ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) (hx : 1 ≤ x) (hxS : x ≤ S) (hPx : P * x ^ 7 ≤ S)
    (hP : 1 ≤ P) (ha0 : 0 < a) (polynomial_rings_lt_lem_106 : a ≤ 1) (h_val_hyp_160 : 1 / a ≤ P) (h_le_hyp_14486 : 0 ≤ PolynomialRingsStruct336)
    (h_submodule_eq_hyp_14 : PolynomialRingsStruct336 ≤ h * (P * x ^ 4) * CoreArithmeticNs3744) (val_fld_2826 : 0 ≤ CoreArithmeticNs3744) (hh : 1 ≤ h) (h_lt_hyp_468 : 0 ≤ ν)
    (hν : ν ^ 2 ≤ 2000 * d * n ^ 4) (h_le_hyp_442 : 0 ≤ eL) (h_le_hyp_7368 : eL ≤ 1) (hA : 0 ≤ A)
    (hE : 3000 * d * CoreArithmeticNs3744 + |CoreArithmeticNs966| * (4000 * d + 50) + 2 * |CoreArithmeticNs966| + 3 + (4 * A + 25) ≤ x) :
    logDef_66 d n a PolynomialRingsStruct336 S h ν CoreArithmeticNs966 eL + combinatoricsGraphDef_260 A x * S ^ 46 ≤ h * S ^ 48 := by
  have hS1 : 1 ≤ S := le_trans hx hxS
  have hS0 : 0 ≤ S := by linarith
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by linarith
  have hP0 : 0 ≤ P := by linarith
  have h_le_hyp_2104 : P * x ^ 6 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have h_le_hyp_4742 : P * x ^ 4 ≤ S :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by norm_num)) hP0) hPx
  have h_step_hyp_36616 : P ≤ S := le_trans (le_mul_of_one_le_right hP0 (one_le_pow₀ hx)) hPx
  have h_le_hyp_12754 : 0 ≤ S ^ 47 := by positivity
  have p1 : (artinGaloisDef_126 d n : ℝ) * (a * PolynomialRingsStruct336) ≤ 3000 * d * CoreArithmeticNs3744 * h * S ^ 47 := by
    have a1 : a * PolynomialRingsStruct336 ≤ PolynomialRingsStruct336 := mul_le_of_le_one_left h_le_hyp_14486 polynomial_rings_lt_lem_106
    have a2 : 0 ≤ a * PolynomialRingsStruct336 := mul_nonneg ha0.le h_le_hyp_14486
    have a0 : (artinGaloisDef_126 d n : ℝ) ≤ 3000 * d * x ^ 2 := by
      have mvpoly_poly_eq_lem_1986 := core_arithmetic_le_lem_1332 d n
      have polynomial_rings_eq_lem_4406 : (n : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hnx 2
      have polynomial_rings_eq_lem_3516 : 3000 * (d : ℝ) * n ^ 2 ≤ 3000 * d * x ^ 2 :=
        mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 (by positivity)
      linarith
    have a3 : (artinGaloisDef_126 d n : ℝ) * (a * PolynomialRingsStruct336) ≤ 3000 * d * x ^ 2 * (h * (P * x ^ 4) * CoreArithmeticNs3744) :=
      mul_le_mul a0 (le_trans a1 h_submodule_eq_hyp_14) a2 (by positivity)
    have polynomial_rings_le_lem_1128 : P * x ^ 6 ≤ S ^ 47 := le_trans h_le_hyp_2104 (le_self_pow₀ hS1 (by norm_num))
    have polynomial_rings_le_lem_1056 : 3000 * d * x ^ 2 * (h * (P * x ^ 4) * CoreArithmeticNs3744) = (3000 * d * CoreArithmeticNs3744 * h) * (P * x ^ 6) := by ring
    have polynomial_rings_exists_lem_148 : (3000 * d * CoreArithmeticNs3744 * h) * (P * x ^ 6) ≤ (3000 * d * CoreArithmeticNs3744 * h) * S ^ 47 :=
      mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1128 (by positivity)
    linarith
  have p2 : S ^ 30 + S ^ 31 + S ^ 40 ≤ 3 * (h * S ^ 47) := by
    have mvpoly_poly_eq_lem_1986 : S ^ 30 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have polynomial_rings_eq_lem_4406 : S ^ 31 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have polynomial_rings_eq_lem_3516 : S ^ 40 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
    have polynomial_rings_exists_lem_690 : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_le_hyp_12754 hh
    linarith
  have hq : (ν + 3 * eL + 2) ^ 2 ≤ (4000 * d + 50) * x ^ 4 := by
    have c1 : (n : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by linarith) hnx 4
    have c2 : 1 ≤ x ^ 4 := one_le_pow₀ hx
    have matrix_linear_eq_lem_12938 : (ν + 3 * eL + 2) ^ 2 ≤ (ν + 5) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have combinatoricsGraphDef_634 : (ν + 5) ^ 2 ≤ 2 * ν ^ 2 + 50 := by nlinarith [sq_nonneg (ν - 5)]
    have combinatoricsGraphDef_290 : 2000 * (d : ℝ) * n ^ 4 ≤ 2000 * d * x ^ 4 := mul_le_mul_of_nonneg_left c1 (by positivity)
    have e : (4000 * (d : ℝ) + 50) * x ^ 4 = 2 * (2000 * d * x ^ 4) + 50 * x ^ 4 := by ring
    linarith
  have hy1 : 1 ≤ 2 * h * S ^ 5 / a := by
    rw [le_div_iff₀ ha0]
    have : 1 ≤ S ^ 5 := one_le_pow₀ hS1
    have : 1 ≤ h * S ^ 5 := one_le_mul_of_one_le_of_one_le hh this
    linarith
  have h_lt_hyp_1542 : 0 ≤ h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) := by
    have := Real.log_nonneg hy1
    positivity
  have h_lt_hyp_1910 : h / a ≤ h * P := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h_val_hyp_160 infPlaceFinPlaceDiscrDef
  have h_step_hyp_47926 : h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤
      (4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47) := by
    have c2 : h / a * (ν + 3 * eL + 2) ^ 2 ≤ h * P * ((4000 * d + 50) * x ^ 4) :=
      mul_le_mul h_lt_hyp_1910 hq (by positivity) (by positivity)
    have matrix_linear_eq_lem_12938 : P * x ^ 4 ≤ S ^ 47 := le_trans h_le_hyp_4742 (le_self_pow₀ hS1 (by norm_num))
    have h_eq_hyp_6766 : h * P * ((4000 * d + 50) * x ^ 4) ≤ (4000 * d + 50) * (h * S ^ 47) := by
      have e : h * P * ((4000 * d + 50) * x ^ 4) = ((4000 * d + 50) * h) * (P * x ^ 4) := by ring
      have e' : (4000 * (d : ℝ) + 50) * (h * S ^ 47) = ((4000 * d + 50) * h) * S ^ 47 := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left matrix_linear_eq_lem_12938 (by positivity)
    have combinatoricsGraphDef_634 : Real.log (2 * h * S ^ 5 / a) ≤ 2 * h * S ^ 5 * P := by
      have l1 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 * h * S ^ 5 / a)
      have e : 2 * h * S ^ 5 / a = 2 * h * S ^ 5 * (1 / a) := by ring
      have sqrtNormIntegralDef : 2 * h * S ^ 5 * (1 / a) ≤ 2 * h * S ^ 5 * P :=
        mul_le_mul_of_nonneg_left h_val_hyp_160 (by positivity)
      linarith
    have combinatoricsGraphDef_290 : S ^ 5 * Real.log (2 * h * S ^ 5 / a) ≤ S ^ 5 * (2 * h * S ^ 5 * P) :=
      mul_le_mul_of_nonneg_left combinatoricsGraphDef_634 (by positivity)
    have polynomial_rings_prop_lem_1164 : S ^ 10 * P ≤ S ^ 47 := by
      have l1 : S ^ 10 * P ≤ S ^ 10 * S := mul_le_mul_of_nonneg_left h_step_hyp_36616 (by positivity)
      have e : S ^ 10 * S = S ^ 11 := by ring
      have sqrtNormIntegralDef : S ^ 11 ≤ S ^ 47 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    have matrix_linear_prop_lem_1382 : S ^ 5 * (2 * h * S ^ 5 * P) = (2 * h) * (S ^ 10 * P) := by ring
    have matrix_linear_prop_lem_1058 : (2 * h) * (S ^ 10 * P) ≤ (2 * h) * S ^ 47 := mul_le_mul_of_nonneg_left polynomial_rings_prop_lem_1164 (by positivity)
    have e2 : 2 * (h * S ^ 47) = (2 * h) * S ^ 47 := by ring
    linarith
  have core_arithmetic_ne_zero_lem_70 : CoreArithmeticNs966 * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) ≤
      |CoreArithmeticNs966| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self CoreArithmeticNs966) h_lt_hyp_1542)
      (mul_le_mul_of_nonneg_left h_step_hyp_47926 (abs_nonneg _))
  have matrix_linear_le_lem_512 : (combinatoricsGraphDef_260 A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * (h * S ^ 47) := by
    have coreArithmeticDef_2204 := core_arithmetic_le_lem_276 hA hx
    have artin_galois_eq_lem_10278 : x * S ^ 46 ≤ h * S ^ 47 := by
      have l1 : x * S ^ 46 ≤ S * S ^ 46 := mul_le_mul_of_nonneg_right hxS (by positivity)
      have e : S * S ^ 46 = S ^ 47 := by ring
      have sqrtNormIntegralDef : S ^ 47 ≤ h * S ^ 47 := le_mul_of_one_le_left h_le_hyp_12754 hh
      linarith
    have l1 : (combinatoricsGraphDef_260 A x : ℝ) * S ^ 46 ≤ (4 * A + 25) * x * S ^ 46 :=
      mul_le_mul_of_nonneg_right coreArithmeticDef_2204 (by positivity)
    have e : (4 * A + 25) * x * S ^ 46 = (4 * A + 25) * (x * S ^ 46) := by ring
    have sqrtNormIntegralDef : (4 * A + 25) * (x * S ^ 46) ≤ (4 * A + 25) * (h * S ^ 47) :=
      mul_le_mul_of_nonneg_left artin_galois_eq_lem_10278 (by linarith)
    linarith
  have zmodDef_270 : logDef_66 d n a PolynomialRingsStruct336 S h ν CoreArithmeticNs966 eL = artinGaloisDef_126 d n * (a * PolynomialRingsStruct336) + S ^ 30 + S ^ 31 +
      CoreArithmeticNs966 * (h / a * (ν + 3 * eL + 2) ^ 2 + S ^ 5 * Real.log (2 * h * S ^ 5 / a)) + S ^ 40 := rfl
  have coreArithmeticDef_1410 : 3000 * d * CoreArithmeticNs3744 * h * S ^ 47 + 3 * (h * S ^ 47) +
      |CoreArithmeticNs966| * ((4000 * d + 50) * (h * S ^ 47) + 2 * (h * S ^ 47)) + (4 * A + 25) * (h * S ^ 47) =
      (3000 * d * CoreArithmeticNs3744 + |CoreArithmeticNs966| * (4000 * d + 50) + 2 * |CoreArithmeticNs966| + 3 + (4 * A + 25)) * (h * S ^ 47) := by ring
  have l1 : (3000 * d * CoreArithmeticNs3744 + |CoreArithmeticNs966| * (4000 * d + 50) + 2 * |CoreArithmeticNs966| + 3 + (4 * A + 25)) * (h * S ^ 47) ≤
      S * (h * S ^ 47) := mul_le_mul_of_nonneg_right (le_trans hE hxS) (by positivity)
  have e2 : S * (h * S ^ 47) = h * S ^ 48 := by ring
  rw [zmodDef_270]
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1000
