module
public import Proofs.NumberField.NumberFieldPlaceDerivation6

@[expose] public section

noncomputable section
namespace AuxNs3019.Integral
open NumberField Height Module Polynomial aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255
theorem aux_le_lem_5113 {r r' : ℕ} {L u₀ aux_sym_2424 v₀ v₁ v₂ lm aux_sym_9436 : ℝ} (hr' : 1 ≤ r') (h_step_29814 : 2 * r * v₁ ≤ r')
    (hv₂ : 0 ≤ v₂) (hlm : 0 ≤ lm) (hlH : 0 ≤ aux_sym_9436)
    (h : r' * L ≤ 2 * r' * (u₀ + aux_sym_2424 * aux_sym_9436) + 2 * (v₀ + v₁ * lm + v₂ * aux_sym_9436)) :
    r * L ≤ 2 * r * (u₀ + |v₀|) + lm + 2 * r * (aux_sym_2424 + v₂) * aux_sym_9436 := by
  have h_step_23892 : (1 : ℝ) ≤ r' := by exact_mod_cast hr'
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h1 : (r : ℝ) * (r' * L) ≤ r * (2 * r' * (u₀ + aux_sym_2424 * aux_sym_9436) + 2 * (v₀ + v₁ * lm + v₂ * aux_sym_9436)) :=
    mul_le_mul_of_nonneg_left h hr0
  have h2 : (r : ℝ) * v₀ ≤ r' * r * |v₀| := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self v₀) hr0, mul_nonneg hr0 (abs_nonneg v₀)]
  have h3 : 2 * r * v₁ * lm ≤ r' * lm := mul_le_mul_of_nonneg_right h_step_29814 hlm
  have h4 : (r : ℝ) * v₂ * aux_sym_9436 ≤ r' * r * v₂ * aux_sym_9436 := by
    nlinarith [mul_nonneg (mul_nonneg hr0 hv₂) hlH]
  have key : (r' : ℝ) * (r * L) ≤ r' * (2 * r * (u₀ + |v₀|) + lm + 2 * r * (aux_sym_2424 + v₂) * aux_sym_9436) := by
    nlinarith
  exact le_of_mul_le_mul_left key (by linarith)

theorem le_of_exp_log_lem_2 {a m : ℤ} {H r N : ℕ} (ha : 1 ≤ a) (hm : m ≠ 0) (hH : 1 ≤ H) {γ β : ℝ}
    (h_step_3007 : Real.exp γ ≤ N) (h_step_35014 : β ≤ N) (h : r * Real.log a ≤ γ + Real.log |(m : ℝ)| + β * Real.log H) :
    a ^ r ≤ N * H ^ N * |m| := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast (show (0 : ℤ) < a by omega)
  have hm' : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (by exact_mod_cast hm)
  have h_step_47210 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have h_step_39491 : 0 ≤ Real.log H := Real.log_nonneg (by exact_mod_cast hH)
  have e1 : (a : ℝ) ^ r = Real.exp (r * Real.log a) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos ha' r)]
  have e2 : (H : ℝ) ^ N = Real.exp (N * Real.log H) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos h_step_47210 N)]
  have step : (a : ℝ) ^ r ≤ N * (H : ℝ) ^ N * |(m : ℝ)| := by
    rw [e1, e2]
    calc Real.exp (r * Real.log a) ≤ Real.exp (γ + Real.log |(m : ℝ)| + N * Real.log H) :=
          Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right h_step_35014 h_step_39491])
      _ = Real.exp γ * |(m : ℝ)| * Real.exp (N * Real.log H) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log hm']
      _ ≤ N * |(m : ℝ)| * Real.exp (N * Real.log H) := by gcongr
      _ = N * Real.exp (N * Real.log H) * |(m : ℝ)| := by ring
  have hcast : ((a ^ r : ℤ) : ℝ) ≤ ((N * H ^ N * |m| : ℤ) : ℝ) := by
    push_cast
    exact step
  exact_mod_cast hcast
end AuxNs3019.Integral
