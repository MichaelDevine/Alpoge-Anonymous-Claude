module

public import Proofs.General.ExpLog6

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs6602

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_log_le_lem_17 (a : ℝ) (ha : 0 ≤ a) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (η η' h Z : ℝ) (q₀ K₁ : ℕ) (hh : 0 < h)
    (hη : 0 < η') (hη₁ : η' ≤ 1 / 50), x ^ (-a) ≤ η → η * x ^ (-7 : ℝ) ≤ η' → (K₁ : ℝ) * η' = Real.log x → x ≤ q₀ →
    (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) ≤ Z →
    h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) ≤ (expDef_56 x η' h q₀ K₁ hh hη hη₁).β ∧
      (expDef_56 x η' h q₀ K₁ hh hη hη₁).β ≤ h * x / (q₀ : ℝ) ^ 2 ∧
      ((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ) ≤ Z ∧
      Real.exp ((expDef_56 x η' h q₀ K₁ hh hη hη₁).K * (expDef_56 x η' h q₀ K₁ hh hη hη₁).η) ≤ Z := by
  refine ⟨3, ?_⟩
  intro x hx η η' h Z q₀ K₁ hh hη hη₁ h_step_20214 h_step_54383 hK₁ hxq aux_sym_5944
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq3 : (3 : ℝ) ≤ q₀ := le_trans hx hxq
  have aux_sym_2439 : (0 : ℝ) < q₀ := by linarith
  have aux_sym_5010 : (0 : ℝ) < (q₀ : ℝ) ^ 2 := by positivity
  have h_step_22765 : x ≤ (q₀ : ℝ) ^ 2 := by nlinarith
  set A := Real.log ((q₀ : ℝ) ^ 2 / x) with h_step_53407
  have hA : 0 ≤ A := Real.log_nonneg ((one_le_div hx0).mpr h_step_22765)
  have h_step_42429 : Real.exp (-A) = x / (q₀ : ℝ) ^ 2 := by
    rw [Real.exp_neg, Real.exp_log (div_pos aux_sym_5010 hx0), inv_div]
  have h_step_50933 : Real.log ((q₀ : ℝ) ^ 2) = A + Real.log x := by
    rw [h_step_53407, Real.log_div aux_sym_5010.ne' hx0.ne']; ring
  set aux_sym_9807 := logDef_48 x η' q₀ with h_step_5626
  have h_step_37112 : A / η' ≤ (aux_sym_9807 : ℝ) := Nat.le_ceil _
  have h_step_19969 : (aux_sym_9807 : ℝ) < A / η' + 1 := Nat.ceil_lt_add_one (div_nonneg hA hη.le)
  have hlo : A ≤ (aux_sym_9807 : ℝ) * η' := (div_le_iff₀ hη).mp h_step_37112
  have hhi : (aux_sym_9807 : ℝ) * η' < A + η' := by
    have := mul_lt_mul_of_pos_right h_step_19969 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h_step_21851 : η' ≤ 1 := by linarith
  have hβ : (expDef_56 x η' h q₀ K₁ hh hη hη₁).β = h * Real.exp (-((aux_sym_9807 : ℝ) * η')) := rfl
  have hK : ((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ) = (aux_sym_9807 : ℝ) + K₁ := by
    show ((aux_sym_9807 + K₁ : ℕ) : ℝ) = _
    push_cast; ring
  have h_step_22329 : (expDef_56 x η' h q₀ K₁ hh hη hη₁).η = η' := rfl
  have hS : ((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η' ≤ Real.log ((q₀ : ℝ) ^ 2) + 1 := by
    rw [hK, add_mul, hK₁, h_step_50933]; linarith
  have h_step_7959 : Real.log ((q₀ : ℝ) ^ 2) + 1 ≤ (q₀ : ℝ) ^ 2 := by
    have := Real.log_le_sub_one_of_pos aux_sym_5010; linarith
  have h_step_6298 : 1 ≤ x ^ (a + 7) * η' := by
    have aux_sym_5406 : x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      have : a + 7 + (-a + -7) = 0 := by ring
      rw [this, Real.rpow_zero]
    have h1 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η * x ^ (-7 : ℝ) :=
      mul_le_mul_of_nonneg_right h_step_20214 (Real.rpow_nonneg hx0.le _)
    have h2 : x ^ (-a) * x ^ (-7 : ℝ) ≤ η' := le_trans h1 h_step_54383
    calc (1 : ℝ) = x ^ (a + 7) * (x ^ (-a) * x ^ (-7 : ℝ)) := aux_sym_5406.symm
      _ ≤ x ^ (a + 7) * η' := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hx0.le _)
  have h_step_46004 : x ^ (a + 7) ≤ x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hxpos : 0 ≤ x ^ (a + 7) := Real.rpow_nonneg hx0.le _
  have h_step_28230 : 1 ≤ x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_step_28835 : (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 10 := by
    have h_step_21241 : (3 : ℝ) ≤ (q₀ : ℝ) ^ 8 := by
      calc (3 : ℝ) ≤ q₀ := hq3
        _ = (q₀ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (q₀ : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (q₀ : ℝ) ^ 2 * 3 ≤ (q₀ : ℝ) ^ 2 * (q₀ : ℝ) ^ 8 := mul_le_mul_of_nonneg_left h_step_21241 aux_sym_5010.le
      _ = (q₀ : ℝ) ^ 10 := by ring
  have h_step_51894 : (q₀ : ℝ) ^ 10 ≤ Z := le_trans (le_mul_of_one_le_right (by positivity) h_step_28230) aux_sym_5944
  have h_step_9279 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    rw [hβ]
    have hle : -(A + 1) ≤ -((aux_sym_9807 : ℝ) * η') := by linarith
    have : Real.exp (-(A + 1)) = x / (q₀ : ℝ) ^ 2 / Real.exp 1 := by
      rw [neg_add, Real.exp_add, h_step_42429, Real.exp_neg, div_eq_mul_inv]
      ring
    calc h * x / (Real.exp 1 * (q₀ : ℝ) ^ 2) = h * Real.exp (-(A + 1)) := by
          rw [this]; field_simp
      _ ≤ h * Real.exp (-((aux_sym_9807 : ℝ) * η')) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
  ·
    rw [hβ]
    have hle : -((aux_sym_9807 : ℝ) * η') ≤ -A := by linarith
    calc h * Real.exp (-((aux_sym_9807 : ℝ) * η')) ≤ h * Real.exp (-A) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) hh.le
      _ = h * x / (q₀ : ℝ) ^ 2 := by rw [h_step_42429]; ring
  ·
    have hK0 : (0 : ℝ) ≤ ((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ) := Nat.cast_nonneg _
    calc ((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ)
        ≤ ((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * (x ^ (a + 7) * η') :=
          le_mul_of_one_le_right hK0 h_step_6298
      _ = (((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η') * x ^ (a + 7) := by ring
      _ ≤ (q₀ : ℝ) ^ 2 * x ^ (a + 7) :=
          mul_le_mul_of_nonneg_right (le_trans hS h_step_7959) hxpos
      _ ≤ (q₀ : ℝ) ^ 10 * x ^ (4 * (a + 30)) := by
          apply mul_le_mul (by nlinarith) h_step_46004 hxpos (by positivity)
      _ ≤ Z := aux_sym_5944
  ·
    rw [h_step_22329]
    calc Real.exp (((expDef_56 x η' h q₀ K₁ hh hη hη₁).K : ℝ) * η')
        ≤ Real.exp (Real.log ((q₀ : ℝ) ^ 2) + 1) := Real.exp_le_exp.mpr hS
      _ = (q₀ : ℝ) ^ 2 * Real.exp 1 := by rw [Real.exp_add, Real.exp_log aux_sym_5010]
      _ ≤ (q₀ : ℝ) ^ 2 * 3 := mul_le_mul_of_nonneg_left h_step_9279 aux_sym_5010.le
      _ ≤ (q₀ : ℝ) ^ 10 := h_step_28835
      _ ≤ Z := h_step_51894

end aux_sym_10207.AuxNs6602
