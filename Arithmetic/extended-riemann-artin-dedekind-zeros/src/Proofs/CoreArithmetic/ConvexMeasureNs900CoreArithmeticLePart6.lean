module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmetic1774

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

theorem core_arithmetic_le_lem_1010 : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    1 ≤ polynomial_rings_ne_zero_lem_12 a x * ackermannBound A₁ x * polynomial_rings_le_lem_8 C A₁ a x * polynomial_rings_not_lem_24 C A₁ a x ∧
      ((polynomial_rings_ne_zero_lem_12 a x * ackermannBound A₁ x * polynomial_rings_le_lem_8 C A₁ a x * polynomial_rings_not_lem_24 C A₁ a x : ℕ) : ℝ) ≤ x ^ absAbsDef_14 C A₁ a := by
  intro C cp ϑ A₁ a
  refine ⟨2, ?_⟩
  intro x hx η n m L side h
  have hC : 1 ≤ C := h.prop_fld_1250
  have hA : 20 ≤ A₁ := h.prop_fld_120
  have hxpos : 0 < x := by linarith
  have hx0 : 0 ≤ x := hxpos.le
  have hx1 : 1 ≤ x := by linarith
  set b := polynomial_rings_le_lem_12 a with h_step_hyp_47810
  set K := IsCoreArithmeticLePred110 C A₁ with h_step_hyp_22068
  have hb : 6 ≤ b := by
    simp only [h_step_hyp_47810, polynomial_rings_le_lem_12]
    linarith [le_max_right a 4]
  have h_le_hyp_7348 : 30 ≤ K := by
    simp only [h_step_hyp_22068, IsCoreArithmeticLePred110]
    omega
  have hKr : (30 : ℝ) ≤ K := by exact_mod_cast h_le_hyp_7348
  set s := C * b * (K : ℝ) ^ 3 with h_step_hyp_21154
  have h_mvpoly_poly_eq_hyp_2 : (27000 : ℝ) ≤ (K : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 30) hKr 3
    norm_num at this
    linarith
  have h_le_hyp_3484 : (K : ℝ) ^ 2 ≤ (K : ℝ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_hyp_50392 : 25 * b ≤ b * (K : ℝ) ^ 3 := by nlinarith
  have hs1 : b * 25 ≤ s := by
    have : b * (K : ℝ) ^ 3 ≤ C * (b * (K : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) hC
    rw [h_step_hyp_21154]
    nlinarith
  have det_eq_lem_132 : b * K * K * C ≤ s := by
    calc b * K * K * C = (C * b) * (K : ℝ) ^ 2 := by ring
      _ ≤ (C * b) * (K : ℝ) ^ 3 := mul_le_mul_of_nonneg_left h_le_hyp_3484 (by positivity)
      _ = s := by rw [h_step_hyp_21154]
  have hs0 : 0 ≤ s := by rw [h_step_hyp_21154]; positivity
  set w := x ^ s with h_step_hyp_2108
  have hw1 : 1 ≤ w := Real.one_le_rpow hx1 hs0
  have hw0 : 0 ≤ w := by linarith
  set v := (x ^ A₁) ^ 2 with h_step_hyp_56988
  have hv1 : 1 ≤ v := one_le_pow₀ (Real.one_le_rpow hx1 (by linarith))
  have abs_sum_le_lem_246 : 0 ≤ v := by linarith
  have e1 : coreArithmeticDef_2952 a x ^ 25 = x ^ (b * ((25 : ℕ) : ℝ)) := by
    simp only [coreArithmeticDef_2952, ← h_step_hyp_47810]
    rw [Real.rpow_mul_natCast hx0]
  have matrix_linear_eq_lem_9940 : coreArithmeticDef_1682 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ)) := by
    simp only [coreArithmeticDef_1682, coreArithmeticDef_2648, coreArithmeticDef_2952, ← h_step_hyp_47810, ← h_step_hyp_22068]
    rw [Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0]
  have matrix_linear_eq_lem_662 : coreArithmeticDef_2244 C A₁ a x = x ^ (b * (K : ℝ) * (K : ℝ) * ((30 * K : ℕ) : ℝ)) := by
    rw [show coreArithmeticDef_2244 C A₁ a x = coreArithmeticDef_1682 C A₁ a x ^ (30 * K) from rfl, matrix_linear_eq_lem_9940, ← Real.rpow_mul_natCast hx0]
  have h_lt_hyp_1244 : 0 < coreArithmeticDef_1682 C A₁ a x := by rw [matrix_linear_eq_lem_9940]; exact Real.rpow_pos_of_pos hxpos _
  have h_ne_zero_hyp_668 : 0 < coreArithmeticDef_2244 C A₁ a x := by rw [matrix_linear_eq_lem_662]; exact Real.rpow_pos_of_pos hxpos _
  have h_step_hyp_7990 : coreArithmeticDef_1682 C A₁ a x ^ C = x ^ (b * K * K * C) := by rw [matrix_linear_eq_lem_9940, ← Real.rpow_mul hx0]
  have h_step_hyp_6258 : coreArithmeticDef_1682 C A₁ a x ^ (25 * C) = x ^ (b * K * K * C * ((25 : ℕ) : ℝ)) := by
    rw [matrix_linear_eq_lem_9940, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have h_step_hyp_7132 : coreArithmeticDef_2244 C A₁ a x ^ C = w ^ 30 := by
    rw [matrix_linear_eq_lem_662, ← Real.rpow_mul hx0, h_step_hyp_2108, ← Real.rpow_mul_natCast hx0]
    congr 1
    rw [h_step_hyp_21154]
    push_cast
    ring
  have h3C : coreArithmeticDef_1682 C A₁ a x ^ C ≤ w := by
    rw [h_step_hyp_7990, h_step_hyp_2108]
    exact Real.rpow_le_rpow_of_exponent_le hx1 det_eq_lem_132
  have h_le_hyp_536 : 0 ≤ coreArithmeticDef_1682 C A₁ a x ^ C := Real.rpow_nonneg h_lt_hyp_1244.le _
  have core_arithmetic_le_lem_1142 : (polynomial_rings_ne_zero_lem_12 a x : ℝ) ≤ 2 * w := by
    have hy0 : 0 ≤ coreArithmeticDef_2952 a x ^ 25 := by rw [e1]; positivity
    have hc := Nat.ceil_lt_add_one hy0
    have hy : coreArithmeticDef_2952 a x ^ 25 ≤ w := by
      rw [e1, h_step_hyp_2108]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
    simp only [polynomial_rings_ne_zero_lem_12]
    linarith
  have h_le_hyp_8318 : (ackermannBound A₁ x : ℝ) ≤ 2 * v := by
    have e : (x ^ (-A₁))⁻¹ ^ 2 = v := by rw [h_step_hyp_56988, Real.rpow_neg hx0, inv_inv]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (x ^ (-A₁))⁻¹ ^ 2 by positivity)
    simp only [ackermannBound]
    rw [e] at hc ⊢
    linarith
  have hn1 : (polynomial_rings_le_lem_8 C A₁ a x : ℝ) ≤ 2 * w ^ 25 := by
    have hy0 : 0 ≤ coreArithmeticDef_1682 C A₁ a x ^ (25 * C) := Real.rpow_nonneg h_lt_hyp_1244.le _
    have hc := Nat.ceil_lt_add_one hy0
    have hy : coreArithmeticDef_1682 C A₁ a x ^ (25 * C) ≤ w ^ 25 := by
      rw [h_step_hyp_6258, h_step_hyp_2108, ← Real.rpow_mul_natCast hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; nlinarith)
    have h_le_hyp_12534 : 1 ≤ w ^ 25 := one_le_pow₀ hw1
    simp only [polynomial_rings_le_lem_8]
    linarith
  have h_le_hyp_3954 : (0 : ℝ) ≤ polynomial_rings_le_lem_8 C A₁ a x := Nat.cast_nonneg _
  have hn2 : (polynomial_rings_not_lem_24 C A₁ a x : ℝ) ≤ 442 * w ^ 60 := by
    have hB0 : 0 ≤ 10 * (coreArithmeticDef_1682 C A₁ a x ^ C * polynomial_rings_le_lem_8 C A₁ a x) + coreArithmeticDef_2244 C A₁ a x ^ C := by
      have := Real.rpow_nonneg h_ne_zero_hyp_668.le C
      positivity
    have hB : 10 * (coreArithmeticDef_1682 C A₁ a x ^ C * polynomial_rings_le_lem_8 C A₁ a x) + coreArithmeticDef_2244 C A₁ a x ^ C ≤ 21 * w ^ 30 := by
      have h1 : coreArithmeticDef_1682 C A₁ a x ^ C * polynomial_rings_le_lem_8 C A₁ a x ≤ w * (2 * w ^ 25) := mul_le_mul h3C hn1 h_le_hyp_3954 hw0
      have h2 : w ^ 26 ≤ w ^ 30 := pow_le_pow_right₀ hw1 (by norm_num)
      have e : w * (2 * w ^ 25) = 2 * w ^ 26 := by ring
      rw [h_step_hyp_7132]
      linarith
    have hsq : (10 * (coreArithmeticDef_1682 C A₁ a x ^ C * polynomial_rings_le_lem_8 C A₁ a x) + coreArithmeticDef_2244 C A₁ a x ^ C) ^ 2 ≤ 441 * w ^ 60 := by
      calc (10 * (coreArithmeticDef_1682 C A₁ a x ^ C * polynomial_rings_le_lem_8 C A₁ a x) + coreArithmeticDef_2244 C A₁ a x ^ C) ^ 2 ≤ (21 * w ^ 30) ^ 2 :=
            pow_le_pow_left₀ hB0 hB 2
        _ = 441 * w ^ 60 := by ring
    have hc := Nat.ceil_lt_add_one (sq_nonneg (10 * (coreArithmeticDef_1682 C A₁ a x ^ C * polynomial_rings_le_lem_8 C A₁ a x) + coreArithmeticDef_2244 C A₁ a x ^ C))
    have h_eq_hyp_332 : 1 ≤ w ^ 60 := one_le_pow₀ hw1
    simp only [polynomial_rings_not_lem_24]
    linarith
  have hpos : ∀ y : ℝ, 0 < y → 0 < ⌈y⌉₊ := fun y hy => Nat.ceil_pos.2 hy
  refine ⟨?_, ?_⟩
  · have p0 : 0 < polynomial_rings_ne_zero_lem_12 a x := hpos _ (by rw [e1]; exact Real.rpow_pos_of_pos hxpos _)
    have p1 : 0 < ackermannBound A₁ x := hpos _ (by have := Real.rpow_pos_of_pos hxpos (-A₁); positivity)
    have p2 : 0 < polynomial_rings_le_lem_8 C A₁ a x := hpos _ (Real.rpow_pos_of_pos h_lt_hyp_1244 _)
    have core_arithmetic_ne_zero_lem_70 : 0 < polynomial_rings_not_lem_24 C A₁ a x := hpos _ (by
      have := Real.rpow_pos_of_pos h_ne_zero_hyp_668 C
      have := Real.rpow_nonneg h_lt_hyp_1244.le C
      positivity)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p0 p1) p2) core_arithmetic_ne_zero_lem_70
  · have coreArithmeticDef_660 : x ^ absAbsDef_14 C A₁ a = w ^ 200 * v * x ^ 20 := by
      have e : absAbsDef_14 C A₁ a = s * ((200 : ℕ) : ℝ) + A₁ * ((2 : ℕ) : ℝ) + 1 * ((20 : ℕ) : ℝ) := by
        simp only [absAbsDef_14, ← h_step_hyp_47810, ← h_step_hyp_22068]
        rw [h_step_hyp_21154]
        push_cast
        ring
      rw [e, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_mul_natCast hx0, Real.rpow_mul_natCast hx0,
        Real.rpow_mul_natCast hx0, Real.rpow_one]
    have h_step_hyp_51208 : (0 : ℝ) ≤ polynomial_rings_ne_zero_lem_12 a x := Nat.cast_nonneg _
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ ackermannBound A₁ x := Nat.cast_nonneg _
    have h_ne_zero_hyp_1030 : (0 : ℝ) ≤ polynomial_rings_not_lem_24 C A₁ a x := Nat.cast_nonneg _
    push_cast
    calc (polynomial_rings_ne_zero_lem_12 a x : ℝ) * ackermannBound A₁ x * polynomial_rings_le_lem_8 C A₁ a x * polynomial_rings_not_lem_24 C A₁ a x
        ≤ (2 * w) * (2 * v) * (2 * w ^ 25) * (442 * w ^ 60) := by
          apply mul_le_mul _ hn2 h_ne_zero_hyp_1030 (by positivity)
          apply mul_le_mul _ hn1 h_le_hyp_3954 (by positivity)
          exact mul_le_mul core_arithmetic_le_lem_1142 h_le_hyp_8318 core_arithmetic_exists_lem_758 (by positivity)
      _ = 3536 * w ^ 86 * v := by ring
      _ ≤ x ^ 20 * w ^ 200 * v := by
          have h1 : w ^ 86 ≤ w ^ 200 := pow_le_pow_right₀ hw1 (by norm_num)
          have h2 : (3536 : ℝ) ≤ x ^ 20 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 20)
          exact mul_le_mul_of_nonneg_right (mul_le_mul h2 h1 (by positivity) (by positivity)) abs_sum_le_lem_246
      _ = x ^ absAbsDef_14 C A₁ a := by rw [coreArithmeticDef_660]; ring

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
