module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs574

theorem core_arithmetic_prop_of_log_lem_18 {A A₁ h₁ CP x η h_step_hyp_42068 : ℝ} {n eq eA h₀ : ℕ} (val_fld_5760 : 4 ≤ A) (hA₁ : A₁ = 30 * A + 40)
    (hh₁ : A₁ ≤ h₁) (h_ne_zero_hyp_1404 : 20 * A + 20 ≤ h₁) (h_le_hyp_1434 : 1 ≤ CP) (h_le_hyp_7894 : 10 ^ 4 ≤ x) (h_lt_hyp_1032 : 0 < η)
    (hη : η ≤ x ^ (-h₁)) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (h_le_hyp_4022 : 0 ≤ Real.log x)
    (val_fld_2546 : Real.log x ^ 6 ≤ x) (h_eq_hyp_2686 : 10 ^ 4 * (CP + 1) * Real.log x ^ 6 ≤ n)
    (heq : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3) (h_step_hyp_44916 : eA ≤ eq)
    (h_log_le_hyp_594 : x ^ (2 * A + 2) < 2 ^ h₀) (h_log_le_hyp_72 : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2))
    (hε0 : 0 ≤ h_step_hyp_42068) (hε : h_step_hyp_42068 ≤ (n : ℝ) ^ (-3 : ℝ) + x ^ (-(A₁ / 3))) :
    (h_step_hyp_42068 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) ≤ 1 / 2 ∧
    (2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀)) * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) + 3 * η ≤ x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by linarith
  have h_step_hyp_15042 : ∀ a : ℝ, 0 ≤ x ^ a := fun a => Real.rpow_nonneg hx0.le a
  have xle : ∀ a b : ℝ, a ≤ b → x ^ a ≤ x ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have h_step_hyp_60772 : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have h_step_hyp_54252 : x ^ (-1 : ℝ) ≤ 1 / 10 ^ 4 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_le_hyp_7894
  have key : ∀ c : ℝ, c ≤ -A - 1 → x ^ c ≤ x ^ (-A) / 10 ^ 4 := by
    intro c hc
    calc x ^ c ≤ x ^ (-A + -1) := xle _ _ (by linarith)
      _ = x ^ (-A) * x ^ (-1 : ℝ) := (h_step_hyp_60772 _ _).symm
      _ ≤ x ^ (-A) * (1 / 10 ^ 4) := mul_le_mul_of_nonneg_left h_step_hyp_54252 (h_step_hyp_15042 _)
      _ = x ^ (-A) / 10 ^ 4 := by ring
  have core_arithmetic_eq_lem_1284 : x ^ (-A) ≤ 1 := (xle _ _ (by linarith)).trans_eq (Real.rpow_zero x)
  have matrix_linear_exists_lem_1318 : 0 ≤ x ^ (-A) := h_step_hyp_15042 _
  have val_fld_5668 : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have h_log_le_hyp_262 : 1 ≤ Real.log x ^ 6 := one_le_pow₀ val_fld_5668
  have h_log_le_hyp_644 : 10 ^ 4 * Real.log x ^ 6 ≤ n := by
    nlinarith only [h_eq_hyp_2686, mul_nonneg (by linarith : (0 : ℝ) ≤ CP) (by positivity : (0 : ℝ) ≤ Real.log x ^ 6)]
  have h_le_hyp_12584 : CP ≤ x / 10 ^ 4 := by
    nlinarith only [h_eq_hyp_2686, hnx, mul_le_mul_of_nonneg_left h_log_le_hyp_262 (by linarith : (0 : ℝ) ≤ CP + 1)]
  have heq2 : (eq : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    calc (eq : ℝ) ^ 2 = (eq : ℝ) * eq := sq _
      _ ≤ (2 * n * Real.log x ^ 3) * (2 * n * Real.log x ^ 3) :=
          mul_self_le_mul_self (Nat.cast_nonneg _) heq
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h_sqrt_le_hyp_38 : Real.sqrt η ≤ x ^ (-(A₁ / 2)) := by
    have h_eq_hyp_8490 : η ≤ x ^ (-(A₁ / 2)) * x ^ (-(A₁ / 2)) := by
      rw [h_step_hyp_60772]; exact hη.trans (xle _ _ (by linarith))
    exact (Real.sqrt_le_sqrt h_eq_hyp_8490).trans_eq (Real.sqrt_mul_self (h_step_hyp_15042 _))
  have h_norm_le_hyp_32 : Real.sqrt η ≤ x ^ (-(A₁ / 4)) := h_sqrt_le_hyp_38.trans (xle _ _ (by linarith))
  have hB : CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η) ≤
      (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
    calc CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)
        ≤ (x / 10 ^ 4) * x * (3 * x ^ (-(A₁ / 4))) :=
          mul_le_mul (mul_le_mul h_le_hyp_12584 hnx core_arithmetic_le_lem_1142.le (div_nonneg hx0.le (by norm_num))) (by linarith)
            (add_nonneg (add_nonneg (h_step_hyp_15042 _) (h_step_hyp_15042 _)) (Real.sqrt_nonneg _))
            (mul_nonneg (div_nonneg hx0.le (by norm_num)) hx0.le)
      _ = 3 / 10 ^ 4 * (x ^ (2 : ℝ) * x ^ (-(A₁ / 4))) := by rw [Real.rpow_two]; ring
      _ = 3 / 10 ^ 4 * x ^ ((2 : ℝ) + -(A₁ / 4)) := by rw [h_step_hyp_60772]
      _ ≤ 3 / 10 ^ 4 * (x ^ (-3 * A - 2) * x ^ (-3 * A - 2)) := by
          rw [h_step_hyp_60772]; exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
      _ ≤ (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
          nlinarith only [mul_nonneg (h_step_hyp_15042 (-3 * A - 2)) (h_step_hyp_15042 (-3 * A - 2))]
  have h_eq_hyp_5644 : Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-3 * A - 2) / 16 :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_mul_self (div_nonneg (h_step_hyp_15042 _) (by norm_num)))
  have val_fld_5822 : (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η))
        ≤ (2 * x ^ (2 * A + 2)) * (x ^ (-3 * A - 2) / 16) :=
          mul_le_mul h_log_le_hyp_72 h_eq_hyp_5644 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (h_step_hyp_15042 _))
      _ = (x ^ (2 * A + 2) * x ^ (-3 * A - 2)) / 8 := by ring
      _ = x ^ (-A) / 8 := by rw [h_step_hyp_60772, show 2 * A + 2 + (-3 * A - 2) = -A by ring]
  have val_fld_6406 : (2 : ℝ) ^ h₀ * η ≤ x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * η ≤ (2 * x ^ (2 * A + 2)) * x ^ (-h₁) :=
          mul_le_mul h_log_le_hyp_72 hη h_lt_hyp_1032.le (mul_nonneg (by norm_num) (h_step_hyp_15042 _))
      _ = 2 * x ^ (2 * A + 2 + -h₁) := by rw [mul_assoc, h_step_hyp_60772]
      _ ≤ 2 * (x ^ (-A) / 10 ^ 4) := by
          exact mul_le_mul_of_nonneg_left (key _ (by linarith)) (by norm_num)
      _ ≤ x ^ (-A) / 8 := by linarith
  have val_fld_5644 : Real.sqrt (n / 2 ^ h₀) ≤ x ^ (-A) / 8 := by
    have hp : (0 : ℝ) < 2 ^ h₀ := by positivity
    have e : x ^ (-A) * x ^ (-A) * x ^ (2 * A + 2) = x ^ 2 := by
      rw [h_step_hyp_60772, h_step_hyp_60772, show -A + -A + (2 * A + 2) = (2 : ℝ) by ring, Real.rpow_two]
    have h_eq_hyp_8490 : (n : ℝ) / 2 ^ h₀ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) := by
      rw [div_le_iff₀ hp]
      calc (n : ℝ) ≤ x := hnx
        _ ≤ x ^ 2 / 64 := by nlinarith only [mul_le_mul_of_nonneg_left h_le_hyp_7894 hx0.le, h_le_hyp_7894]
        _ = (x ^ (-A) / 8) * (x ^ (-A) / 8) * x ^ (2 * A + 2) := by rw [← e]; ring
        _ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) * 2 ^ h₀ :=
            mul_le_mul_of_nonneg_left h_log_le_hyp_594.le
              (mul_nonneg (div_nonneg matrix_linear_exists_lem_1318 (by norm_num)) (div_nonneg matrix_linear_exists_lem_1318 (by norm_num)))
    exact (Real.sqrt_le_sqrt h_eq_hyp_8490).trans_eq (Real.sqrt_mul_self (div_nonneg matrix_linear_exists_lem_1318 (by norm_num)))
  have hQ : (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) ≤ 3 * x ^ (-A) / 8 := by
    rw [mul_add]; linarith only [val_fld_5822, val_fld_6406, val_fld_5644]
  have h_ne_zero_hyp_604 : 0 ≤ (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) h_lt_hyp_1032.le)) (Real.sqrt_nonneg _)
  have hyL : x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ 1 / 10 ^ 4 := by
    calc x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ x ^ (-(A₁ / 3)) * x * x :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnx (h_step_hyp_15042 _)) val_fld_2546 (by positivity)
            (mul_nonneg (h_step_hyp_15042 _) hx0.le)
      _ = x ^ (-(A₁ / 3) + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
      _ ≤ x ^ (-A) / 10 ^ 4 := key _ (by linarith)
      _ ≤ 1 / 10 ^ 4 := by linarith
  have hn3 : (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3 = 1 := by
    rw [Real.rpow_neg core_arithmetic_le_lem_1142.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero 3 core_arithmetic_le_lem_1142.ne')
  have hs : h_step_hyp_42068 + Real.sqrt η ≤ (n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3)) := by
    have : Real.sqrt η ≤ x ^ (-(A₁ / 3)) := h_sqrt_le_hyp_38.trans (xle _ _ (by linarith))
    linarith
  have PolynomialRingsNs244 : (h_step_hyp_42068 + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hs0 : 0 ≤ h_step_hyp_42068 + Real.sqrt η := add_nonneg hε0 (Real.sqrt_nonneg _)
    have hK : 0 ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by positivity
    calc (h_step_hyp_42068 + Real.sqrt η) * n * (eq : ℝ) ^ 2
        ≤ (h_step_hyp_42068 + Real.sqrt η) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left heq2 (mul_nonneg hs0 core_arithmetic_le_lem_1142.le)
      _ = (h_step_hyp_42068 + Real.sqrt η) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) := by ring
      _ ≤ ((n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3))) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) :=
          mul_le_mul_of_nonneg_right hs hK
      _ = 4 * Real.log x ^ 6 * ((n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3) +
            8 * (x ^ (-(A₁ / 3)) * n * Real.log x ^ 6) * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := by
          rw [hn3]
          have h_dvd_hyp_98 := mul_le_mul_of_nonneg_right hyL (sq_nonneg (n : ℝ))
          have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left core_arithmetic_le_lem_1142.le h_le_hyp_3954
          linarith only [h_dvd_hyp_98, hnn, h_log_le_hyp_644]
  have MatrixLinearNs1854 : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 3 * x ^ (-A) / 8 →
      Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro Q h_eq_hyp_802 hQ'
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have h_log_le_hyp_1114 : (eA : ℝ) * Real.log 2 ≤ eq :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) polynomial_rings_mem_of_mvpoly_poly_lem_170).trans (by exact_mod_cast h_step_hyp_44916)
    have h_log_le_hyp_510 : ((eA : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
      calc ((eA : ℝ) * Real.log 2) ^ 2 = ((eA : ℝ) * Real.log 2) * ((eA : ℝ) * Real.log 2) := sq _
        _ ≤ (eq : ℝ) * eq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_608) h_log_le_hyp_1114
        _ = (eq : ℝ) ^ 2 := (sq _).symm
        _ ≤ _ := heq2
    have e2 : x ^ (-A) * x * x = x ^ (-A + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    have h_log_le_hyp_866 : Q * n * Real.log x ^ 6 ≤ 3 / 8 * (1 / 10 ^ 4) := by
      calc Q * n * Real.log x ^ 6 ≤ (3 * x ^ (-A) / 8) * x * x :=
            mul_le_mul (mul_le_mul hQ' hnx core_arithmetic_le_lem_1142.le (by linarith)) val_fld_2546 (by positivity)
              (mul_nonneg (by linarith) hx0.le)
        _ = 3 / 8 * (x ^ (-A) * x * x) := by ring
        _ = 3 / 8 * x ^ (-A + 2) := by rw [e2]
        _ ≤ 3 / 8 * x ^ (-1 : ℝ) := by
            exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
        _ ≤ 3 / 8 * (1 / 10 ^ 4) := by
            exact mul_le_mul_of_nonneg_left h_step_hyp_54252 (by norm_num)
    calc Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ Q * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left h_log_le_hyp_510 (mul_nonneg h_eq_hyp_802 core_arithmetic_le_lem_1142.le)
      _ ≤ (n : ℝ) ^ 2 := by
          have h_dvd_hyp_98 := mul_le_mul_of_nonneg_right h_log_le_hyp_866 (sq_nonneg (n : ℝ))
          linarith only [h_dvd_hyp_98, sq_nonneg (n : ℝ)]
  have h_le_hyp_14462 : 3 * η ≤ 3 * (x ^ (-A) / 10 ^ 4) := by
    have := key (-h₁) (by linarith); linarith
  exact ⟨PolynomialRingsNs244, by linarith only [hQ, core_arithmetic_eq_lem_1284], MatrixLinearNs1854 _ h_ne_zero_hyp_604 hQ, by linarith only [hQ, h_le_hyp_14462, matrix_linear_exists_lem_1318]⟩

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.CoreArithmeticNs574
