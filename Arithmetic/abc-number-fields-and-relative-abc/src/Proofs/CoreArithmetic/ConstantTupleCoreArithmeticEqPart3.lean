import Proofs.MatrixLinear.ConstantTupleSubmodulePrime4
import Proofs.CoreArithmetic.ConstantTupleCoreArithmeticEq

open scoped BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple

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

theorem core_arithmetic_le_lem_1522 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem core_arithmetic_eq_lem_14068 (k s : ℕ) (hk : 1 ≤ k) :
    polynomialRingsDef_390 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold polynomialRingsDef_390
  rw [core_arithmetic_eq_lem_10264 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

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
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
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

theorem core_arithmetic_lt_lem_776 (k s : ℕ) (hk : 1 ≤ k) : 0 < artinGaloisDef_1422 k s := by
  have hX2 := core_arithmetic_le_lem_1522 k s hk
  have h_norm_lt_hyp_42 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [core_arithmetic_eq_lem_10264 k s hk]
  exact one_div_pos.mpr h_norm_lt_hyp_42

end Arithmetic2.ConstantTuple
