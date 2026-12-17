module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs3728

theorem log_le_lem_170 {y b T β τ Θ : ℝ} {r c : ℕ} (hy : 1 ≤ y) (h_step_18595 : Real.log y ≤ Θ) (hb : 100 ≤ b)
    (hlb : Real.log b ≤ Θ) (aux_sym_9572 : 1 ≤ T) (h_step_44532 : T ≤ b) (hr : (r : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ)
    (aux_sym_5102 : Θ ^ (c + 31) ≤ T ^ (1 / 1000 : ℝ)) (hβ : 0 < β) (h_step_8065 : b = β * T) (hτ : β⁻¹ ≤ τ) :
    ∃ q q' : ℕ, 0 < q ∧ 0 < q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * T ^ 10 ≤ q ∧ y * b ^ c ≤ q ∧
      Real.log q + Real.log q' ≤ T ^ (1 / 1000 : ℝ) ∧ Real.log q' ≤ 3 * Θ + 1 ∧ 10 * y * T ≤ τ * q' := by
  have aux_sym_4786 : 0 < T := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have aux_sym_989 : b ≠ 0 := by positivity
  have hy0 : y ≠ 0 := by positivity
  have h_step_23845 : 0 < Θ := by linarith
  have aux_sym_7560 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  set x' : ℝ := y * b ^ 2 with hx'
  have h_step_25306 : y ≤ x' := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb1)
  have h_step_43394 : 1 ≤ x' := hy.trans h_step_25306
  have h_step_2634 : x' ≤ (⌈x'⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_32681 : (⌈x'⌉₊ : ℝ) ≤ 2 * x' := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_39069 : (1 : ℝ) ≤ ⌈x'⌉₊ := h_step_43394.trans h_step_2634
  set X : ℝ := 3 ^ r * (r + 1) * T ^ 10 * b ^ c with h_step_37235
  have h_step_25094 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have h_step_39528 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have h_step_53901 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ aux_sym_9572
  have hbc : (1 : ℝ) ≤ b ^ c := one_le_pow₀ hb1
  have h_step_54353 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_25094 h_step_39528) h_step_53901
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le h_step_54353 hbc
  have h_step_5195 : 3 ^ r * (r + 1) * T ^ 10 ≤ X := le_mul_of_one_le_right (by linarith) hbc
  have h_step_42629 : b ^ c ≤ X := le_mul_of_one_le_left (by linarith) h_step_54353
  set q' : ℕ := ⌈x'⌉₊ with h_step_32437
  have h_step_5671 : (q' : ℝ) * X ≤ (⌈(q' : ℝ) * X⌉₊ : ℝ) := Nat.le_ceil _
  have h_step_31944 : (1 : ℝ) ≤ (q' : ℝ) * X := one_le_mul_of_one_le_of_one_le h_step_39069 hX1
  have h_step_31836 : (⌈(q' : ℝ) * X⌉₊ : ℝ) ≤ 2 * ((q' : ℝ) * X) :=
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  set q : ℕ := ⌈(q' : ℝ) * X⌉₊ with h_step_8192
  have aux_sym_1386 : (1 : ℝ) ≤ q := h_step_31944.trans h_step_5671
  have h_step_12648 : Real.log q' ≤ 3 * Θ + 1 := by
    calc Real.log q' ≤ Real.log (2 * x') := Real.log_le_log (by linarith) h_step_32681
      _ = Real.log 2 + (Real.log y + 2 * Real.log b) := by
          rw [hx', Real.log_mul (by norm_num) (mul_ne_zero hy0 (pow_ne_zero _ aux_sym_989)),
            Real.log_mul hy0 (pow_ne_zero _ aux_sym_989), Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Θ + 1 := by linarith
  have h_step_25416 : 0 ≤ Real.log q' := Real.log_nonneg h_step_39069
  have h_step_43164 : Real.log X ≤ (c + 13) * Θ := by
    have h_step_27671 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hlr : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < r + 1); linarith
    have h_step_10141 : Real.log T ≤ Θ := (Real.log_le_log aux_sym_4786 h_step_44532).trans hlb
    have e : Real.log X = r * Real.log 3 + Real.log ((r : ℝ) + 1) + 10 * Real.log T + c * Real.log b := by
      have h3 : (3 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
      have hT' : T ^ 10 ≠ 0 := pow_ne_zero _ aux_sym_4786.ne'
      rw [h_step_37235, Real.log_mul (mul_ne_zero (mul_ne_zero h3 hr0) hT') (pow_ne_zero _ aux_sym_989),
        Real.log_mul (mul_ne_zero h3 hr0) hT', Real.log_mul h3 hr0, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    have h1 : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h_step_27671 (Nat.cast_nonneg _)
    have h2 : (c : ℝ) * Real.log b ≤ c * Θ := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)
    rw [e]
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  have hlq : Real.log q ≤ (c + 18) * Θ := by
    calc Real.log q ≤ Real.log (2 * ((q' : ℝ) * X)) := Real.log_le_log (by linarith) h_step_31836
      _ = Real.log 2 + Real.log q' + Real.log X := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]
          ring
      _ ≤ (c + 18) * Θ := by nlinarith
  refine ⟨q, q', by exact_mod_cast (show (0 : ℝ) < q by linarith), by exact_mod_cast (show (0 : ℝ) < q' by linarith),
    ?_, ?_, ?_, h_step_12648, ?_⟩
  · calc (q' : ℝ) * 3 ^ r * (r + 1) * T ^ 10 = (q' : ℝ) * (3 ^ r * (r + 1) * T ^ 10) := by ring
      _ ≤ (q' : ℝ) * X := mul_le_mul_of_nonneg_left h_step_5195 (by linarith)
      _ ≤ q := h_step_5671
  · calc y * b ^ c ≤ (q' : ℝ) * X :=
          mul_le_mul (h_step_25306.trans h_step_2634) h_step_42629 (by positivity) (by linarith)
      _ ≤ q := h_step_5671
  · have hb2 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (c + 30)
    have h2p : (2 : ℝ) ^ (c + 30) ≤ Θ ^ (c + 30) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hk : ((c : ℝ) + 30) * Θ ≤ Θ ^ (c + 31) := by
      rw [pow_succ]
      norm_num at hb2
      exact mul_le_mul_of_nonneg_right (by linarith) h_step_23845.le
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  · have e : β⁻¹ * x' = y * b * T := by rw [hx', h_step_8065]; field_simp
    calc 10 * y * T = y * T * 10 := by ring
      _ ≤ y * T * b := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = β⁻¹ * x' := by rw [e]; ring
      _ ≤ β⁻¹ * q' := mul_le_mul_of_nonneg_left h_step_2634 (inv_nonneg.2 hβ.le)
      _ ≤ τ * q' := mul_le_mul_of_nonneg_right hτ (by linarith)

end aux_sym_10207.aux_sym_142.AuxNs3728
