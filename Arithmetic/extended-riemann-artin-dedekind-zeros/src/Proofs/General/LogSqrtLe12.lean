module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace aux_sym_10207.LogSqrtNs7

theorem aux_le_lem_3979 {u v : ℝ} (aux_sym_6589 : 0 ≤ v) (h : u ^ 2 ≤ v ^ 2) : u ≤ v := by
  by_contra hc
  push_neg at hc
  nlinarith [mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < u + v)]

theorem aux_le_lem_2920 {t v : ℝ} (aux_sym_6589 : 0 ≤ v) (h : t ≤ v ^ 2) : Real.sqrt t ≤ v := by
  by_cases ht : 0 ≤ t
  · exact aux_le_lem_3979 aux_sym_6589 (by rw [Real.sq_sqrt ht]; exact h)
  · rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 ht).le]; exact aux_sym_6589

theorem aux_le_lem_468 {t I x S : ℝ} (hI : 0 ≤ I) (hx : 0 ≤ x) (h : t ≤ I * (x ^ 2 * S)) :
    Real.sqrt t ≤ Real.sqrt I * (x * Real.sqrt S) := by
  have e : Real.sqrt I * (x * Real.sqrt S) = Real.sqrt (I * (x ^ 2 * S)) := by
    rw [Real.sqrt_mul hI, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hx]
  rw [e]
  exact Real.sqrt_le_sqrt h

theorem log_sqrt_le_lem_79 {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_sqrt hx.le
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  linarith

theorem log_le_lem_630 {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have h0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 := log_sqrt_le_lem_79 (by linarith : (0 : ℝ) < x)
  have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
  nlinarith [pow_le_pow_left₀ h0 h1 2]

theorem aux_decl_39 (d aux_sym_2031 aux_sym_3883 : ℝ) (hd : 0 ≤ d) (h_step_4739 : 0 ≤ aux_sym_2031) (h_step_48370 : 0 ≤ aux_sym_3883) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x → ∀ lq h_step_53872 m : ℝ, 0 ≤ lq → lq ≤ Real.log 2 + aux_sym_2031 * Real.log x →
      0 ≤ h_step_53872 → h_step_53872 ≤ aux_sym_3883 * Real.log x → 0 ≤ m → m ≤ x * Real.log x ^ 2 + 1 →
      Real.sqrt (d * m * h_step_53872 + 1) + x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 ∧
        2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
  have h_step_49406 := mul_nonneg hd h_step_4739
  have h_step_29461 := mul_nonneg hd h_step_48370
  refine ⟨8 * d * (5 + 3 * aux_sym_2031) + 4 * (5 * d * aux_sym_3883 + 1) + 1, by nlinarith, ?_⟩
  intro x hx lq h_step_53872 m h_step_49658 hlq h_step_38502 h_step_37881 hm0 hm
  have hx1 : 1 ≤ x := by nlinarith
  have hx0 : 0 < x := by linarith
  have h_step_13788 : Real.log x ≤ x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have aux_sym_7560 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have h_step_12648 : lq ≤ 1 + aux_sym_2031 * x := by have := mul_le_mul_of_nonneg_left h_step_13788 h_step_4739; linarith
  have hS1 : x + 3 * lq + 1 ≤ (5 + 3 * aux_sym_2031) * x := by nlinarith
  have h_step_23563 : 8 * d * (5 + 3 * aux_sym_2031) ≤ x := by nlinarith
  have h_step_48475 : 4 * (5 * d * aux_sym_3883 + 1) ≤ x := by nlinarith
  have hS : 4 * (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 := by
    have h1 : 2 * d * (x + 3 * lq + 1) ≤ 2 * d * ((5 + 3 * aux_sym_2031) * x) :=
      mul_le_mul_of_nonneg_left hS1 (by linarith)
    have h2 : 8 * d * (5 + 3 * aux_sym_2031) * x ≤ x * x := mul_le_mul_of_nonneg_right h_step_23563 hx0.le
    nlinarith
  have hsS : 2 * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x := by
    have : Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x / 2 := aux_le_lem_2920 (by linarith) (by nlinarith)
    linarith
  refine ⟨?_, hsS⟩
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have h_step_21979 : m ≤ 5 * x ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (log_le_lem_630 hx1) hx0.le
    nlinarith
  have h_step_23229 : h_step_53872 ≤ aux_sym_3883 * x := le_trans h_step_37881 (mul_le_mul_of_nonneg_left h_step_13788 h_step_48370)
  have hR : d * m * h_step_53872 + 1 ≤ (x ^ 2 / 2) ^ 2 := by
    have h1 : d * m * h_step_53872 ≤ d * (5 * x ^ 2) * (aux_sym_3883 * x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_21979 hd) h_step_23229 h_step_38502 (mul_nonneg hd (by positivity))
    have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx1
    have h2 : 4 * (5 * d * aux_sym_3883 + 1) * x ^ 3 ≤ x * x ^ 3 :=
      mul_le_mul_of_nonneg_right h_step_48475 (pow_nonneg hx0.le 3)
    nlinarith
  have h_step_29834 : Real.sqrt (d * m * h_step_53872 + 1) ≤ x ^ 2 / 2 := aux_le_lem_2920 (by positivity) hR
  have hxS : x * Real.sqrt (2 * d * (x + 3 * lq + 1)) ≤ x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_left hsS hx0.le
    nlinarith
  linarith

end aux_sym_10207.LogSqrtNs7

end
