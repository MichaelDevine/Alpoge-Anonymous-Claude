module
public import Proofs.WittSubspace.IntegralDefsArtinGaloisMem

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module Polynomial Arithmetic2.V AbcStatement Corollaries.Curves
theorem abs_le_lem_1156 {r r' : ℕ} {L u₀ tensorLiouvilleDef_56 v₀ v₁ v₂ lm coreArithmeticDef_2504 : ℝ} (hr' : 1 ≤ r') (h_le_hyp_8322 : 2 * r * v₁ ≤ r')
    (hv₂ : 0 ≤ v₂) (hlm : 0 ≤ lm) (hlH : 0 ≤ coreArithmeticDef_2504)
    (h : r' * L ≤ 2 * r' * (u₀ + tensorLiouvilleDef_56 * coreArithmeticDef_2504) + 2 * (v₀ + v₁ * lm + v₂ * coreArithmeticDef_2504)) :
    r * L ≤ 2 * r * (u₀ + |v₀|) + lm + 2 * r * (tensorLiouvilleDef_56 + v₂) * coreArithmeticDef_2504 := by
  have h_ne_zero_hyp_844 : (1 : ℝ) ≤ r' := by exact_mod_cast hr'
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (r : ℝ) * (r' * L) ≤ r * (2 * r' * (u₀ + tensorLiouvilleDef_56 * coreArithmeticDef_2504) + 2 * (v₀ + v₁ * lm + v₂ * coreArithmeticDef_2504)) :=
    mul_le_mul_of_nonneg_left h hr0
  have h2 : (r : ℝ) * v₀ ≤ r' * r * |v₀| := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self v₀) hr0, mul_nonneg hr0 (abs_nonneg v₀)]
  have h3 : 2 * r * v₁ * lm ≤ r' * lm := mul_le_mul_of_nonneg_right h_le_hyp_8322 hlm
  have h4 : (r : ℝ) * v₂ * coreArithmeticDef_2504 ≤ r' * r * v₂ * coreArithmeticDef_2504 := by
    nlinarith [mul_nonneg (mul_nonneg hr0 hv₂) hlH]
  have key : (r' : ℝ) * (r * L) ≤ r' * (2 * r * (u₀ + |v₀|) + lm + 2 * r * (tensorLiouvilleDef_56 + v₂) * coreArithmeticDef_2504) := by
    nlinarith
  exact le_of_mul_le_mul_left key (by linarith)

theorem abs_le_of_log_exp_lem {a m : ℤ} {H r N : ℕ} (ha : 1 ≤ a) (hm : m ≠ 0) (hH : 1 ≤ H) {γ β : ℝ}
    (h_le_hyp_838 : Real.exp γ ≤ N) (h_le_hyp_9822 : β ≤ N) (h : r * Real.log a ≤ γ + Real.log |(m : ℝ)| + β * Real.log H) :
    a ^ r ≤ N * H ^ N * |m| := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have hm' : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  have h_lt_hyp_1960 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h_log_hyp_368 : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  have e1 : (a : ℝ) ^ r = Real.exp (r * Real.log a) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos ha' r)]
  have e2 : (H : ℝ) ^ N = Real.exp (N * Real.log H) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos h_lt_hyp_1960 N)]
  have step : (a : ℝ) ^ r ≤ N * (H : ℝ) ^ N * |(m : ℝ)| := by
    rw [e1, e2]
    calc Real.exp (r * Real.log a) ≤ Real.exp (γ + Real.log |(m : ℝ)| + N * Real.log H) :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h_le_hyp_9822 h_log_hyp_368])
      _ = Real.exp γ * |(m : ℝ)| * Real.exp (N * Real.log H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hm']
      _ ≤ N * |(m : ℝ)| * Real.exp (N * Real.log H) := by gcongr
      _ = N * Real.exp (N * Real.log H) * |(m : ℝ)| := by ring
  have hcast : ((a ^ r : ℤ) : ℝ) ≤ ((N * H ^ N * |m| : ℤ) : ℝ) := by
    push_cast
    exact step
  exact_mod_cast hcast
end Corollaries.Integral
