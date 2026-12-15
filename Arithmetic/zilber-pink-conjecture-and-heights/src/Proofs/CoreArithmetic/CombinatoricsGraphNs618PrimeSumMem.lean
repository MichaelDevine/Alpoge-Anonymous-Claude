module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618LogExpPrime
public import Proofs.CoreArithmetic.AnalyticZeroFreeSumMem1548
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureEqPart19

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

namespace AnalyticZeroFree

open Real Filter

theorem prime_sum_mem_lem (n : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Finset.Iic n with p.Prime, f p = ∑ p ∈ Finset.Ioc 0 n with p.Prime, f p := by
  congr 1

theorem prime_sum_le_lem_8 {x x' Z : ℝ} {m : ℕ} (hx : 1 ≤ x) (polynomial_rings_eq_of_mvpoly_poly_lem_560 : √x ≤ m) (hms : (m : ℝ) < √x + 1)
    (IsConvexMeasureExistsPred82 : 1 ≤ Z) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (integralDef_44 (x / p) / x - integralDef_44 (x' / p) / x') ≤
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, log p *
        (integralDef_44 ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
          integralDef_44 (x' / p) / x') + 24 * (2 * log Z + 2) / √x := by
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have hxx : √x * √x = x := mul_self_sqrt (by linarith)
  have hx0 : 0 < x := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hlo : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h3 : x * (3 / √x) = 3 * √x := by
    rw [show x * (3 / √x) = 3 * (x / √x) by ring, div_sqrt]
  have hhi : (m : ℝ) ^ 2 ≤ x * (1 + 3 / √x) := by
    rw [mul_add, mul_one, h3]
    nlinarith [mul_lt_mul'' hms hms hm0 hm0]
  have matrix_linear_mem_of_ideal_lem_42 := prime_abs_sum_le_lem_6 (κ := integralDef_44)
    (fun y₀ y₁ h₀ h₁ => abs_le_lem_888 h₀ h₁) hx0 hlo hhi IsConvexMeasureExistsPred82
  rw [prime_sum_mem_lem, prime_sum_mem_lem, ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  refine le_trans (Finset.sum_le_sum fun p _ => ?_) matrix_linear_mem_of_ideal_lem_42
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (log_natCast_nonneg p)
  rw [abs_sub_comm]
  exact le_trans (le_of_eq (by ring)) (le_abs_self _)

theorem core_arithmetic_eq_lem_13904 : IsConvexMeasureLtPred54 := by
  unfold IsConvexMeasureLtPred54 IsLogPrimeSumEventuallyPred2
  intro hW hH h_step_hyp_9172 hC hR δ hδ
  obtain ⟨c, c', IsSumEqPred54, cH, hc, C, h_step_hyp_146⟩ := log_exp_prime_le_lem hW hH h_step_hyp_9172 hC hR
  obtain ⟨D, m₀, hP⟩ := log_le_lem_1234 c c' IsSumEqPred54 cH hc
  have hb : 0 < 1 / 2 - δ := by linarith
  have diff_on_diff_exists_lem_8 := (isLittleO_log_rpow_rpow_atTop ((2 * c + 4 : ℕ) : ℝ) hb).bound one_pos
  refine ⟨(|C| + 96) * |D| ^ (2 * c + 4), ?_⟩
  filter_upwards [diff_on_diff_exists_lem_8, eventually_ge_atTop (max 4 ((m₀ : ℝ) ^ 2))] with x hxl hx
  have h_le_hyp_7894 : 4 ≤ x := le_trans (le_max_left _ _) hx
  have h_le_hyp_11662 : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have det_eq_lem_132 : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h_le_hyp_7894
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have h_step_hyp_62116 : (m : ℝ) ≤ x := by nlinarith
  have h_le_hyp_9072 : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have h_le_hyp_2606 : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt h_le_hyp_11662
    exact_mod_cast h.trans polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨P, h_step_hyp_19884⟩ := hP m h_le_hyp_2606
  have h_exp_le_hyp_154 : 2 ≤ Real.exp (P.L * P.g.η) := P.exp_le_fld_6
  have h_lt_hyp_1278 : 0 < Real.exp (P.L * P.g.η) := exp_pos _
  have val_fld_588 : 1 ≤ (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2 := by
    have : 1 ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine ⟨Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2, ?_, (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2, le_rfl, ?_⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 h_exp_le_hyp_154) (sq_nonneg (m : ℝ))]
  have matrix_linear_mem_of_ideal_lem_42 := prime_sum_le_lem_8 (x' := Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) (by linarith) polynomial_rings_eq_of_mvpoly_poly_lem_560 hms val_fld_588
  have hat := h_step_hyp_146 m P
  have h_eq_hyp_1326 : (P.L : ℝ) * P.g.η ≤ log (Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x) := by
    have h : Real.exp (P.L * P.g.η) ≤ Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2 / x := by
      rw [le_div_iff₀ hx0]
      exact mul_le_mul_of_nonneg_left h_le_hyp_9072 h_lt_hyp_1278.le
    calc (P.L : ℝ) * P.g.η = log (Real.exp (P.L * P.g.η)) := (log_exp _).symm
      _ ≤ _ := log_le_log h_lt_hyp_1278 h
  have h_le_hyp_12394 : 2 ≤ P.ℓ := P.prop_fld_1668
  have h_le_hyp_4900 : 0 ≤ P.ℓ ^ (2 * c + 4) := pow_nonneg (by linarith) _
  have h_le_hyp_4344 : P.ℓ ≤ P.ℓ ^ (2 * c + 4) := le_self_pow₀ (by linarith) (by omega)
  have hlm : 0 ≤ log (m : ℝ) := log_nonneg (by linarith)
  have h_step_hyp_42786 : P.ℓ ≤ |D| * log x :=
    h_step_hyp_19884.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) hlm).trans
      (mul_le_mul_of_nonneg_left (log_le_log hm0 h_step_hyp_62116) (abs_nonneg D)))
  have hL : log x ^ (2 * c + 4) ≤ x ^ (1 / 2 - δ) := by
    have h_step_hyp_15620 : 0 ≤ log x := log_nonneg (by linarith)
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg h_step_hyp_15620 _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have deriv_coeff_nat_deg_le_lem_6 : P.ℓ ^ (2 * c + 4) ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 4) ≤ (|D| * log x) ^ (2 * c + 4) := pow_le_pow_left₀ (by linarith) h_step_hyp_42786 _
      _ = |D| ^ (2 * c + 4) * log x ^ (2 * c + 4) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 4) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hZT : log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ :=
    (log_le_log (by linarith) P.schemes_curves_le_lem_160).trans P.log_abs_le_lem_82
  have h_ne_zero_hyp_1960 : 0 < √x := by linarith
  have val_fld_2826 : C * P.ℓ ^ (2 * c + 4) / m ≤ |C| * P.ℓ ^ (2 * c + 4) / √x :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) h_le_hyp_4900) hm0.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) h_le_hyp_4900) h_ne_zero_hyp_1960 polynomial_rings_eq_of_mvpoly_poly_lem_560)
  have val_fld_1674 : 24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      96 * P.ℓ ^ (2 * c + 4) / √x :=
    div_le_div_of_nonneg_right (by linarith) hs0
  have hE : C * P.ℓ ^ (2 * c + 4) / m +
      24 * (2 * log ((Real.exp (P.L * P.g.η) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
    calc _ ≤ |C| * P.ℓ ^ (2 * c + 4) / √x + 96 * P.ℓ ^ (2 * c + 4) / √x := add_le_add val_fld_2826 val_fld_1674
      _ = (|C| + 96) * P.ℓ ^ (2 * c + 4) / √x := by ring
      _ ≤ (|C| + 96) * (|D| ^ (2 * c + 4) * x ^ (1 / 2 - δ)) / √x := by
        gcongr
      _ = (|C| + 96) * |D| ^ (2 * c + 4) * x ^ (-δ) := by
        rw [sqrt_eq_rpow, mul_div_assoc, mul_div_assoc, ← rpow_sub hx0,
          show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
        ring
  linarith

end AnalyticZeroFree
