import Proofs.MatrixLinear.ConstantTuplePolynomialRingsLe
import Proofs.CoreArithmetic.ConstantTupleCoreArithmeticEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple

theorem abs_le_lem_1012 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem abs_le_lem_1876 : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := abs_le_lem_1876 (k + 3)
    rw [pow_succ]
    nlinarith

theorem core_arithmetic_lt_lem_390 (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have core_arithmetic_exists_lem_718 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h_le_hyp_916 := abs_le_lem_1876 k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_le_hyp_7358 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (abs_le_lem_1012 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with h_step_hyp_54166
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h_le_hyp_7358) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h_le_hyp_7358 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith

theorem core_arithmetic_eq_lem_10264 (k s : ℕ) (hk : 1 ≤ k) :
    artinGaloisDef_1422 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : polynomialRingsDef_244 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold polynomialRingsDef_244; field_simp
  unfold artinGaloisDef_1422 mvpoly_poly_coeff_le_lem_92 mvpoly_poly_tot_deg_eq_lem_16
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold polynomialRingsDef_244
  push_cast
  field_simp
  ring

theorem core_arithmetic_le_lem_4938 (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (abs_le_lem_1012 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have h_eq_hyp_6714 : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) h_eq_hyp_6714
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

theorem core_arithmetic_le_lem_1522 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem core_arithmetic_eq_lem_14068 (k s : ℕ) (hk : 1 ≤ k) :
    polynomialRingsDef_390 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold polynomialRingsDef_390
  rw [core_arithmetic_eq_lem_10264 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem core_arithmetic_le_lem_1418 (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    matrix_linear_eq_of_cont_lem_18 d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : matrix_linear_eq_of_cont_lem_18 d n k s ≤ absDef_420 (k * k) (polynomialRingsDef_390 k s) :=
    core_arithmetic_eq_lem_7086.1 (n * d) (k * k) (polynomialRingsDef_390 k s) (polynomialRingsDef_390 k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := core_arithmetic_eq_lem_7086.2 (k * k) (polynomialRingsDef_390 k s)
  have hX := core_arithmetic_le_lem_4938 k s hs
  have hw := (abs_le_lem_1012 k).le
  have h3 : 8 * polynomialRingsDef_390 k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [core_arithmetic_eq_lem_14068 k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have h_le_hyp_9114 : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc matrix_linear_eq_of_cont_lem_18 d n k s ≤ (8 * polynomialRingsDef_390 k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]

theorem core_arithmetic_le_lem_1822 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : sumDef_160 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have hq : 0 < mvpoly_poly_tot_deg_eq_lem_16 k := by unfold mvpoly_poly_tot_deg_eq_lem_16; positivity
  have core_arithmetic_eq_of_has_deriv_lem_2 : polynomialRingsDef_244 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold polynomialRingsDef_244; field_simp
  have hr0 : 0 ≤ polynomialRingsDef_244 k / (k : ℝ) ^ 2 := by rw [core_arithmetic_eq_of_has_deriv_lem_2]; positivity
  have h_le_hyp_14932 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : polynomialRingsDef_244 k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [core_arithmetic_eq_of_has_deriv_lem_2, div_le_one (by positivity)]; linarith
  have h_le_hyp_5810 : (k : ℝ) * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [core_arithmetic_eq_of_has_deriv_lem_2, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h_abs_hyp_36 : ∀ i ∈ Finset.Ioc 0 s,
      mvpoly_poly_coeff_le_lem_92 k s i ≤ 1 / (4 * mvpoly_poly_tot_deg_eq_lem_16 k) * (polynomialRingsDef_244 k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold mvpoly_poly_coeff_le_lem_92
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, mvpoly_poly_coeff_le_lem_92 k s i ≤ 1 / (4 * mvpoly_poly_tot_deg_eq_lem_16 k) * (k * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum h_abs_hyp_36).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have h_step_hyp_7972 : artinGaloisDef_1422 k s ≤ 1 / 2 := by
    rw [core_arithmetic_eq_lem_10264 k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast core_arithmetic_le_lem_1522 k s hk
  have hqs : mvpoly_poly_tot_deg_eq_lem_16 k * ∑ i ∈ Finset.Ioc 0 s, mvpoly_poly_coeff_le_lem_92 k s i ≤ (k * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ mvpoly_poly_tot_deg_eq_lem_16 k * (1 / (4 * mvpoly_poly_tot_deg_eq_lem_16 k) * (k * (polynomialRingsDef_244 k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold sumDef_160
  linarith

theorem core_arithmetic_le_lem_4456 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    polynomialRingsDef_984 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * polynomialRingsDef_244 k) = 4 * (k : ℝ) ^ 4 := by unfold polynomialRingsDef_244; field_simp; ring
  have hc : mvpoly_poly_coeff_le_lem_92 k s 1 * polynomialRingsDef_244 k = 20 * (k : ℝ) ^ 2 * artinGaloisDef_1422 k s := by unfold artinGaloisDef_1422; field_simp
  have h_norm_lt_hyp_42 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := core_arithmetic_le_lem_1522 k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold polynomialRingsDef_984
  rw [he, hc, core_arithmetic_eq_lem_10264 k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (core_arithmetic_le_lem_4938 k s hs)
    have hw := (abs_le_lem_1012 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN

theorem core_arithmetic_le_lem_4106 (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have h_le_hyp_9434 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (abs_le_lem_1012 k) 6
  have matrix_linear_ne_zero_lem_38 := Nat.zero_le (k ^ 2)
  have matrix_linear_mem_lem_616 := Nat.zero_le (k ^ 3)
  have polynomialRingsDef_754 := Nat.zero_le (k ^ 4)
  have h_step_hyp_15942 := Nat.zero_le (k ^ 5)
  have h_norm_hyp_106 := Nat.zero_le (k ^ 6)
  have := core_arithmetic_lt_lem_390 k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this

theorem core_arithmetic_lt_lem_174 (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have h_le_hyp_9434 : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (abs_le_lem_1012 k) 6
  have matrix_linear_ne_zero_lem_38 := Nat.zero_le (k ^ 2)
  have matrix_linear_mem_lem_616 := Nat.zero_le (k ^ 3)
  have polynomialRingsDef_754 := Nat.zero_le (k ^ 4)
  have h_step_hyp_15942 := Nat.zero_le (k ^ 5)
  have h_norm_hyp_106 := Nat.zero_le (k ^ 6)
  have := core_arithmetic_lt_lem_390 k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this

theorem core_arithmetic_lt_lem_754 (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have h_le_hyp_7358 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (abs_le_lem_1012 k) 3
  have matrix_linear_ne_zero_lem_38 := Nat.zero_le (k ^ 2)
  have matrix_linear_mem_lem_616 := Nat.zero_le (k ^ 3)
  have := core_arithmetic_lt_lem_390 k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this

theorem core_arithmetic_lt_lem_822 (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := abs_le_lem_1012 k
  have h_norm_lt_hyp_22 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := core_arithmetic_lt_lem_390 k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [h_norm_lt_hyp_22]; omega)
  simpa using this

theorem core_arithmetic_le_lem_2296 (k : ℕ) : (constantSizeC k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [constantSizeC]

theorem core_arithmetic_lt_lem_388 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    polynomialRingsDef_984 k s s / constantSizeC k < (artinGaloisDef_1422 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := core_arithmetic_le_lem_4938 k s hs
  have h_step_hyp_7972 := core_arithmetic_eq_lem_10264 k s hk
  have E2 := core_arithmetic_lt_lem_174 k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ artinGaloisDef_1422 k s / 2 := by
    rw [h_step_hyp_7972, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [core_arithmetic_le_lem_2296]; positivity)]
  calc polynomialRingsDef_984 k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := core_arithmetic_le_lem_4456 k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (artinGaloisDef_1422 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (constantSizeC k : ℝ) := by
        rw [core_arithmetic_le_lem_2296]; gcongr

theorem core_arithmetic_le_lem_546 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ artinGaloisDef_1422 k s * constantSizeC k := by
  have hXD := core_arithmetic_le_lem_4938 k s hs
  have hX2 := core_arithmetic_le_lem_1522 k s hk
  have CoreArithmeticNs3744 := core_arithmetic_le_lem_4106 k hk
  have h_norm_lt_hyp_42 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [core_arithmetic_eq_lem_10264 k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_norm_lt_hyp_42]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ constantSizeC k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) CoreArithmeticNs3744.le
  exact_mod_cast hN

theorem core_arithmetic_le_lem_2928 (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩

theorem core_arithmetic_le_lem_1030 (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (abs_le_lem_1012 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring

theorem core_arithmetic_le_lem_2958 (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (h_eq_hyp_1590 : 3 * k + 4 ≤ e)
    (matrix_linear_eq_lem_6442 : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < constantSizeC k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ constantSizeC k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ constantSizeC k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have h_mem_hyp_3708 : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have h_le_hyp_4884 : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (core_arithmetic_le_lem_1030 k).trans (Nat.pow_le_pow_right (by norm_num) h_eq_hyp_1590)
  have schemes_curves_mem_lem_272 : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (core_arithmetic_le_lem_2928 k hk).2.2.1
    omega
  have core_arithmetic_eq_lem_1694 : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := abs_le_lem_1012 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_6442
  have h_step_hyp_16318 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) h_mem_hyp_3708
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul schemes_curves_mem_lem_272 (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) schemes_curves_mem_lem_272)) (by omega)
    have mvpoly_poly_eq_lem_1986 : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ h_le_hyp_4884
    have polynomial_rings_eq_lem_4406 : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := h_step_hyp_16318
      _ ≤ constantSizeC k := hHL
  · have matrix_linear_eq_lem_4104 : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have mvpoly_poly_eq_lem_1986 : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left matrix_linear_eq_lem_4104 k
        _ = H ^ (2 * k) := by ring
    have polynomial_rings_eq_lem_4406 : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have polynomial_rings_eq_lem_3516 : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul core_arithmetic_eq_lem_1694 polynomial_rings_eq_lem_3516
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ constantSizeC k := hHL

theorem log_le_lem_412 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    matrix_linear_eq_of_cont_lem_18 d n k s < constantSizeC k ∧
    (k + 1 : ℝ) * Real.log ((matrix_linear_eq_of_cont_lem_18 d n k s + 2) * (k + 1)) + 2 ≤ polynomialRingsDef_244 k / k * constantSizeC k ∧
    (k + 2) ^ (2 * k + 2) * ((matrix_linear_eq_of_cont_lem_18 d n k s + 2) ^ k + 8) ≤ constantSizeC k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := core_arithmetic_le_lem_2928 k hk
  have h_step_hyp_54798 : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := core_arithmetic_lt_lem_754 k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := core_arithmetic_le_lem_2958 k (matrix_linear_eq_of_cont_lem_18 d n k s) _ hk (core_arithmetic_le_lem_1418 d n k s hk hs hd hn)
    (hp.1.trans h_step_hyp_54798) (hp.2.1.trans h_step_hyp_54798) hE
  refine ⟨h1, ?_, h3⟩
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((matrix_linear_eq_of_cont_lem_18 d n k s : ℝ) + 2) * (k + 1) := by positivity
  have diff_on_diff_exists_lem_8 := Real.log_le_sub_one_of_pos hx
  have heq : polynomialRingsDef_244 k / k * (constantSizeC k : ℝ) = (constantSizeC k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold polynomialRingsDef_244; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((matrix_linear_eq_of_cont_lem_18 d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith

theorem core_arithmetic_le_lem_2146 (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ constantSizeC k := by
  have CoreArithmeticNs3744 := core_arithmetic_le_lem_4106 k hk
  have hp := (core_arithmetic_le_lem_2928 k hk).2.2.2.2
  have h3 := core_arithmetic_le_lem_1030 k
  have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold constantSizeC
  omega

theorem log_le_lem_368 (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (constantSizeC k) + k * Real.log (k + 1) + 2 ≤ constantSizeC k / (12 * (k : ℝ) ^ 3) := by
  have hw := abs_le_lem_1012 k
  have CoreArithmeticNs2568 := core_arithmetic_lt_lem_822 k hk
  have h_le_hyp_14672 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_log_eq_hyp_6 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h_le_hyp_4022 : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have h_log_hyp_346 : Real.log (constantSizeC k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [core_arithmetic_le_lem_2296, Real.log_pow]
    exact mul_le_of_le_one_right h_le_hyp_4022 h_log_eq_hyp_6.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ constantSizeC k := by
    have h_step_hyp_1558 := core_arithmetic_le_lem_1030 k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) h_step_hyp_1558
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ constantSizeC k := Nat.pow_le_pow_right (by norm_num) CoreArithmeticNs2568.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ constantSizeC k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr

theorem core_arithmetic_lt_lem_776 (k s : ℕ) (hk : 1 ≤ k) : 0 < artinGaloisDef_1422 k s := by
  have hX2 := core_arithmetic_le_lem_1522 k s hk
  have h_norm_lt_hyp_42 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [core_arithmetic_eq_lem_10264 k s hk]
  exact one_div_pos.mpr h_norm_lt_hyp_42

theorem core_arithmetic_eq_lem_17624 : IsLogLePred80 := by
  intro k s hk hs
  exact ⟨core_arithmetic_lt_lem_388 k s hk hs, core_arithmetic_lt_lem_776 k s hk, core_arithmetic_le_lem_546 k s hk hs, core_arithmetic_le_lem_1822 k s hk hs, log_le_lem_412 k s hk hs, core_arithmetic_le_lem_2146 k hk, log_le_lem_368 k hk⟩

end Arithmetic2.ConstantTuple
