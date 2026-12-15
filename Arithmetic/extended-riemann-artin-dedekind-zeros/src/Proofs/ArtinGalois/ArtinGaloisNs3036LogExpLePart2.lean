module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_exp_le_lem_30 (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (η η' h Z : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h)
    (hη : 0 < η') (hη₁ : η' ≤ 1 / 50), x ^ (-a) ≤ η → η * x ^ (-7 : ℝ) ≤ η' → (K₁ : ℝ) * η' = Real.log x → x ≤ q₀ →
    (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ (expDef_52 x η' h q₀ K₁ hh hη hη₁).β ∧
      (expDef_52 x η' h q₀ K₁ hh hη hη₁).β ≤ h * x / (q₀ : ℝ) ^ 2 ∧
      ((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ) ≤ Z ∧
      Real.exp ((expDef_52 x η' h q₀ K₁ hh hη hη₁).K * (expDef_52 x η' h q₀ K₁ hh hη hη₁).η) ≤ Z := by
  refine ⟨3, ?_⟩
  intro x hx η η' h Z q₀ K₁ hh hη hη₁ h_le_hyp_5626 h_step_hyp_61458 hK₁ hxq IsConvexMeasureExistsPred82
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq3 : (3 : ℝ) ≤ q₀ := le_trans hx hxq
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q₀ := by linarith
  have norm_le_lem_540 : (0 : ℝ) < (q₀ : ℝ) ^ 2 := by positivity
  have h_le_hyp_6336 : x ≤ (q₀ : ℝ) ^ 2 := by nlinarith
  set A := Real.log ((q₀ : ℝ) ^ 2 / x) with h_step_hyp_60346
  have hA : 0 ≤ A := Real.log_nonneg ((one_le_div hx0).mpr h_le_hyp_6336)
  have h_exp_hyp_126 : Real.exp (-A) = x / (q₀ : ℝ) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos norm_le_lem_540 hx0), inv_div]
  have h_log_hyp_518 : Real.log ((q₀ : ℝ) ^ 2) = A + Real.log x := by
    rw [h_step_hyp_60346, Real.log_div norm_le_lem_540.ne' hx0.ne']; ring
  set coreArithmeticDef_2592 := IsLogLePred26 x η' q₀ with h_step_hyp_6436
  have h_le_hyp_10416 : A / η' ≤ (coreArithmeticDef_2592 : ℝ) := Nat.le_ceil _
  have h_lt_hyp_800 : (coreArithmeticDef_2592 : ℝ) < A / η' + 1 := Nat.ceil_lt_add_one (div_nonneg hA hη.le)
  have hlo : A ≤ (coreArithmeticDef_2592 : ℝ) * η' := (div_le_iff₀ hη).mp h_le_hyp_10416
  have hhi : (coreArithmeticDef_2592 : ℝ) * η' < A + η' := by
    have := mul_lt_mul_of_pos_right h_lt_hyp_800 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_le_hyp_6070 : η' ≤ 1 := by linarith
  have hβ : (expDef_52 x η' h q₀ K₁ hh hη hη₁).β = h * Real.exp (-((coreArithmeticDef_2592 : ℝ) * η')) := rfl
  have hK : ((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ) = (coreArithmeticDef_2592 : ℝ) + K₁ := by
    show ((coreArithmeticDef_2592 + K₁ : ℕ) : ℝ) = _
    push_cast; ring
  have h_step_hyp_25232 : (expDef_52 x η' h q₀ K₁ hh hη hη₁).η = η' := rfl
  have hS : ((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η' ≤ Real.log ((q₀ : ℝ) ^ 2) + 1 := by
    rw [hK, add_mul, hK₁, h_log_hyp_518]; linarith
  have h_log_hyp_70 : Real.log ((q₀ : ℝ) ^ 2) + 1 ≤ (q₀ : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos norm_le_lem_540; linarith
  have h_log_eq_hyp_4 : 1 ≤ x ^ (a + 7) * η' := by
    have deriv_coeff_nat_deg_le_lem_6 : x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      have : a + 7 + (-a + -7) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η * x ^ (-7 : ℝ) :=
      mul_le_mul_of_nonneg_right h_le_hyp_5626 (Real.rpow_nonneg hx0.le _)
    have h2 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η' := le_trans h1 h_step_hyp_61458
    calc (1 : ℝ) = x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) := deriv_coeff_nat_deg_le_lem_6.symm
      _ ≤ x ^ (a + 7) * η' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
  have h_val_lt_hyp_34 : x ^ (a + 7) ≤ x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxpos : 0 ≤ x ^ (a + 7) := Real.rpow_nonneg hx0.le _
  have h_le_hyp_7894 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_ne_zero_hyp_1046 : (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 10 := by
    have h_dvd_hyp_98 : (3 : ℝ) ≤ (q₀ : ℝ) ^ 8 := by
      calc (3 : ℝ) ≤ q₀ := hq3
        _ = (q₀ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q₀ : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h_dvd_hyp_98 norm_le_lem_540.le
      _ = (q₀ : ℝ) ^ 10 := by ring
  have h_step_hyp_58618 : (q₀ : ℝ) ^ 10 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity) h_le_hyp_7894) IsConvexMeasureExistsPred82
  have h_eq_hyp_1590 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    rw [hβ]
    have hle : -(A + 1) ≤ -((coreArithmeticDef_2592 : ℝ) * η') := by linarith
    have : Real.exp (-(A + 1)) = x / (q₀ : ℝ) ^ 2 / Real.exp 1 := by
      rw [neg_add, Real.exp_add, h_exp_hyp_126, Real.exp_neg, div_eq_mul_inv]
      ring
    calc h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) = h * Real.exp (-(A + 1)) := by
          rw [this]; field_simp
      _ ≤ h * Real.exp (-((coreArithmeticDef_2592 : ℝ) * η')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
  ·
    rw [hβ]
    have hle : -((coreArithmeticDef_2592 : ℝ) * η') ≤ -A := by linarith
    calc h * Real.exp (-((coreArithmeticDef_2592 : ℝ) * η')) ≤ h * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
      _ = h * x / (q₀ : ℝ) ^ 2 := by rw [h_exp_hyp_126]; ring
  ·
    have hK0 : (0 : ℝ) ≤ ((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ) := Nat.cast_nonneg _
    calc ((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ)
        ≤ ((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * (x ^ (a + 7) * η') :=
          le_mul_of_one_le_right hK0 h_log_eq_hyp_4
      _ = (((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η') * x ^ (a + 7) := by ring
      _ ≤ (q₀ : ℝ) ^ 2 * x ^ (a + 7) :=
          mul_le_mul_of_nonneg_right (le_trans hS h_log_hyp_70) hxpos
      _ ≤ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) := by
          apply mul_le_mul (by nlinarith) h_val_lt_hyp_34 hxpos (by positivity)
      _ ≤ Z := IsConvexMeasureExistsPred82
  ·
    rw [h_step_hyp_25232]
    calc Real.exp (((expDef_52 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η')
        ≤ Real.exp (Real.log ((q₀ : ℝ) ^ 2) + 1) := Real.exp_le_exp.mpr hS
      _ = (q₀ : ℝ) ^ 2 * Real.exp 1 := by rw [Real.exp_add, Real.exp_log norm_le_lem_540]
      _ ≤ (q₀ : ℝ) ^ 2 * 3 := mul_le_mul_of_nonneg_left h_eq_hyp_1590 norm_le_lem_540.le
      _ ≤ (q₀ : ℝ) ^ 10 := h_ne_zero_hyp_1046
      _ ≤ Z := h_step_hyp_58618

end ArtinDedekindLSeries.ArtinGaloisNs3036
