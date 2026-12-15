module
public import Proofs.CoreArithmetic.CoreArithmeticNs1374Log64

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs944
open Finset Real CoreArithmeticNs1374

def coreArithmeticDef_184 (a b : ℝ) : ℝ := negMulLog a + negMulLog b - negMulLog (a + b)

def IsLogExistsPred54 (ε θ : ℝ) : Prop :=
  0 < θ ∧ θ ≤ 1 / 16 ∧ 3 * logDef_64 (2 * θ) ≤ ε / 1024 ∧ ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
    Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ) ∧ θ / τ + 2 * θ ≤ 1 / 2 ∧
    2 * logDef_64 (θ / τ + 2 * θ) ≤ ε / 256

private theorem log_le_lem_1208 {a s q : ℝ} (ha : 0 ≤ a) (convex_measure_prop_lem_1812 : a ≤ s) (hq : 0 < q) :
    a * Real.log s + a * Real.log q - a * Real.log a ≤ q * s - a := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h
    simp only [zero_mul, add_zero, sub_zero, sub_self]
    exact mul_nonneg hq.le convex_measure_prop_lem_1812
  · have hs : 0 < s := lt_of_lt_of_le h convex_measure_prop_lem_1812
    have key : Real.log (q * s / a) ≤ q * s / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) h.ne', Real.log_mul hq.ne' hs.ne'] at key
    have h2 := mul_le_mul_of_nonneg_left key ha
    have e : a * (q * s / a - 1) = q * s - a := by field_simp
    rw [e] at h2
    nlinarith [h2]

private theorem log_le_lem_556 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.log a ≤ a * Real.log (a + b) := by
  rcases eq_or_lt_of_le ha with h | h
  · subst h; simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) ha

private theorem log_le_lem_532 {q : ℝ} (polynomial_rings_eq_lem_1442 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    Real.log (1 / (1 - q)) ≤ 2 * q := by
  have h1 : 0 < 1 - q := by linarith
  have h2 := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
  have h3 : 1 / (1 - q) - 1 = q / (1 - q) := by field_simp; ring
  have h4 : q / (1 - q) ≤ 2 * q := by rw [div_le_iff₀ h1]; nlinarith
  linarith

theorem log_le_lem_976 {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (polynomial_rings_eq_lem_1442 : 0 < q) (polynomial_rings_eq_lem_774 : q < 1) :
    coreArithmeticDef_184 a b ≤ a * Real.log (1 / q) + b * Real.log (1 / (1 - q)) := by
  have h1 := log_le_lem_1208 ha (le_add_of_nonneg_right hb) polynomial_rings_eq_lem_1442
  have h2 := log_le_lem_1208 hb (le_add_of_nonneg_left ha) (sub_pos.mpr polynomial_rings_eq_lem_774)
  unfold coreArithmeticDef_184
  simp only [Real.negMulLog, one_div, Real.log_inv]
  nlinarith [h1, h2]

theorem core_arithmetic_le_lem_2154 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ coreArithmeticDef_184 a b := by
  have h1 := log_le_lem_556 ha hb
  have h2 := log_le_lem_556 hb ha
  rw [add_comm b a] at h2
  unfold coreArithmeticDef_184
  simp only [Real.negMulLog]
  nlinarith [h1, h2]

private theorem sum_le_of_card_lem_20 {θ p m : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (C D : ℤ → ℝ)
    (val_fld_5594 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (h_eq_hyp_8532 : ∀ k ∈ s, D k ≤ m) (h_ne_zero_hyp_2022 : 0 < θ)
    (hθ : θ ≤ 1 / 16) (hp : 0 < p) (matrix_linear_eq_lem_7668 : p ≤ m) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p) :
    ∑ k ∈ s, coreArithmeticDef_184 (C k) (D k) ≤ 2 * n * (logDef_64 (2 * θ) * (m * logDef_64 (p / m))) := by
  have hm : 0 < m := lt_of_lt_of_le hp matrix_linear_eq_lem_7668
  set q := 2 * θ * p / m with hq
  have polynomial_rings_eq_lem_1442 : 0 < q := by positivity
  have polynomial_rings_eq_lem_774 : q ≤ 2 * θ := by rw [hq, div_le_iff₀ hm]; nlinarith
  have h_log_hyp_70 : Real.log (1 / (1 - q)) ≤ 2 * q := log_le_lem_532 polynomial_rings_eq_lem_1442.le (by linarith)
  have hL : 0 ≤ Real.log (1 / q) := Real.log_nonneg (by rw [le_div_iff₀ polynomial_rings_eq_lem_1442]; linarith)
  have step : ∀ k ∈ s, coreArithmeticDef_184 (C k) (D k) ≤ C k * Real.log (1 / q) + m * (2 * q) := by
    intro k hk
    have h1 := log_le_lem_976 (val_fld_5594 k hk) (hD0 k hk) polynomial_rings_eq_lem_1442 (by linarith)
    have h2 : D k * Real.log (1 / (1 - q)) ≤ m * (2 * q) :=
      (mul_le_mul_of_nonneg_left h_log_hyp_70 (hD0 k hk)).trans
        (mul_le_mul_of_nonneg_right (h_eq_hyp_8532 k hk) (by positivity))
    linarith
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hsum : ∑ k ∈ s, coreArithmeticDef_184 (C k) (D k) ≤ (2 * n * θ * p) * Real.log (1 / q) + n * (m * (2 * q)) := by
    calc ∑ k ∈ s, coreArithmeticDef_184 (C k) (D k) ≤ ∑ k ∈ s, (C k * Real.log (1 / q) + m * (2 * q)) := sum_le_sum step
      _ = (∑ k ∈ s, C k) * Real.log (1 / q) + n * (m * (2 * q)) := by
          rw [sum_add_distrib, ← sum_mul, sum_const, hs, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have matrix_linear_iff_lem_194 : m * (2 * q) = 4 * θ * p := by rw [hq]; field_simp; ring
  have h_log_hyp_282 : Real.log (1 / q) = -Real.log (2 * θ) + (Real.log m - Real.log p) := by
    rw [one_div, Real.log_inv, hq, Real.log_div (by positivity) hm.ne', Real.log_mul (by positivity) hp.ne']
    ring
  have hφ1 : logDef_64 (2 * θ) = 2 * θ * (1 + -Real.log (2 * θ)) := by unfold logDef_64; ring
  have hφ2 : m * logDef_64 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logDef_64
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have val_fld_5668 : 0 ≤ -Real.log (2 * θ) := by
    have : Real.log (2 * θ) ≤ 0 := Real.log_nonpos (by positivity) (by linarith)
    linarith
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp matrix_linear_eq_lem_7668
    linarith
  rw [hφ1, hφ2]
  rw [matrix_linear_iff_lem_194, h_log_hyp_282] at hsum
  set L1 := -Real.log (2 * θ)
  set L2 := Real.log m - Real.log p
  have hA : 0 ≤ (n : ℝ) * θ * p * (L1 + L2) := by positivity
  have hB : 0 ≤ (n : ℝ) * θ * p * (L1 * L2) := by positivity
  nlinarith [hA, hB]

private theorem core_arithmetic_prop_of_log_card_lem_26 {ε θ τ p m w : ℝ} (s : Finset ℤ) (n : ℕ) (hs : s.card = n) (A B : ℤ → ℝ)
    (h_ne_zero_hyp_1368 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k) (h_eq_hyp_6110 : ∀ k ∈ s, A k ≤ p) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1)
    (h_ne_zero_hyp_2022 : 0 < θ) (hθ : θ ≤ 1 / 16) (h_le_hyp_8702 : 0 < τ) (diff_on_diff_exists_lem_8 : Real.log (256 / ε) ≤ ε / 256 * Real.log (1 / τ))
    (hξ : θ / τ + 2 * θ ≤ 1 / 2) (h_eq_hyp_5538 : 2 * logDef_64 (θ / τ + 2 * θ) ≤ ε / 256) (hp : 0 < p)
    (matrix_linear_eq_lem_7668 : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, coreArithmeticDef_184 (A k) (B k) ≤ ε / 256 * n * (m * logDef_64 (p / m) + 2 * (m * w)) := by
  have hm : 0 < m := lt_of_lt_of_le hp matrix_linear_eq_lem_7668
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  have hφ2 : m * logDef_64 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
    unfold logDef_64
    rw [Real.log_div hp.ne' hm.ne']
    field_simp
    ring
  have hL2 : 0 ≤ Real.log m - Real.log p := by
    have := Real.log_le_log hp matrix_linear_eq_lem_7668
    linarith
  have h_sum_hyp_348 : ∀ c : ℝ, 0 ≤ c → ∑ k ∈ s, A k * c ≤ n * p * c := by
    intro c hc
    calc ∑ k ∈ s, A k * c ≤ ∑ k ∈ s, p * c := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (h_eq_hyp_6110 k hk) hc
      _ = n * p * c := by rw [sum_const, hs, nsmul_eq_mul]; ring
  rw [hφ2]
  rcases le_or_gt p (τ * m) with h_step_hyp_47216 | h_eq_hyp_6426
  ·
    set o := ε / 256 with ho
    have h_le_hyp_1724 : 0 < o := by positivity
    have h_le_hyp_1830 : o ≤ 1 / 2 := by rw [ho]; linarith
    have hinv : 1 / o = 256 / ε := by rw [ho]; field_simp
    have hlo : Real.log (1 / (1 - o)) ≤ 2 * o := log_le_lem_532 h_le_hyp_1724.le h_le_hyp_1830
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have step : ∀ k ∈ s, coreArithmeticDef_184 (A k) (B k) ≤ A k * Real.log (256 / ε) + B k * (2 * o) := by
      intro k hk
      have h1 := log_le_lem_976 (h_ne_zero_hyp_1368 k hk) (hB0 k hk) h_le_hyp_1724 (by linarith)
      rw [hinv] at h1
      have h2 := mul_le_mul_of_nonneg_left hlo (hB0 k hk)
      linarith
    have hsum : ∑ k ∈ s, coreArithmeticDef_184 (A k) (B k) ≤ n * p * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by
      calc ∑ k ∈ s, coreArithmeticDef_184 (A k) (B k) ≤ ∑ k ∈ s, (A k * Real.log (256 / ε) + B k * (2 * o)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * Real.log (256 / ε) + (∑ k ∈ s, B k) * (2 * o) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact h_sum_hyp_348 _ h_ne_zero_hyp_608
    have h_step_hyp_49116 : Real.log (1 / τ) ≤ Real.log m - Real.log p := by
      rw [← Real.log_div hm.ne' hp.ne']
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_div_iff₀ h_le_hyp_8702 hp]; linarith
    have matrix_linear_eq_lem_8968 : p * Real.log (256 / ε) ≤ o * (p * (Real.log m - Real.log p)) := by
      have := mul_le_mul_of_nonneg_left (diff_on_diff_exists_lem_8.trans (mul_le_mul_of_nonneg_left h_step_hyp_49116 h_le_hyp_1724.le)) hp.le
      linarith
    have val_fld_2436 := mul_le_mul_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 2 * o)
    have e1 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_8968 hN
    have e2 : (n : ℝ) * θ * p * o ≤ n * p * o / 16 := by
      have : 0 ≤ (n : ℝ) * p * o := by positivity
      nlinarith
    have matrix_linear_eq_lem_9940 : 0 ≤ (n : ℝ) * p * o := by positivity
    nlinarith [e1, e2, matrix_linear_eq_lem_9940, val_fld_2436, hsum]
  ·
    set ξ := θ / τ + 2 * θ with h_step_hyp_45016
    have h_ne_zero_hyp_416 : 0 < ξ := by positivity
    have h_log_hyp_366 : Real.log (1 / (1 - ξ)) ≤ 2 * ξ := log_le_lem_532 h_ne_zero_hyp_416.le hξ
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (1 / ξ) := Real.log_nonneg (by rw [le_div_iff₀ h_ne_zero_hyp_416]; linarith)
    have step : ∀ k ∈ s, coreArithmeticDef_184 (A k) (B k) ≤ A k * (2 * ξ) + B k * Real.log (1 / ξ) := by
      intro k hk
      have h1 := log_le_lem_976 (h_ne_zero_hyp_1368 k hk) (hB0 k hk) (by linarith : (0 : ℝ) < 1 - ξ) (by linarith)
      rw [sub_sub_cancel] at h1
      have h2 := mul_le_mul_of_nonneg_left h_log_hyp_366 (h_ne_zero_hyp_1368 k hk)
      linarith
    have h_sum_le_hyp_4 : ∑ k ∈ s, B k ≤ n * (ξ * p) := by
      have h_le_hyp_4012 : m * θ ≤ θ / τ * p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h_le_hyp_8702]; nlinarith
      have : (n : ℝ) * m * w ≤ n * (θ / τ * p) := by
        calc (n : ℝ) * m * w ≤ n * m * θ := by gcongr
          _ = n * (m * θ) := by ring
          _ ≤ _ := by gcongr
      rw [h_step_hyp_45016]; nlinarith
    have hsum : ∑ k ∈ s, coreArithmeticDef_184 (A k) (B k) ≤ n * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) := by
      calc ∑ k ∈ s, coreArithmeticDef_184 (A k) (B k) ≤ ∑ k ∈ s, (A k * (2 * ξ) + B k * Real.log (1 / ξ)) := sum_le_sum step
        _ = ∑ k ∈ s, A k * (2 * ξ) + (∑ k ∈ s, B k) * Real.log (1 / ξ) := by rw [sum_add_distrib, sum_mul]
        _ ≤ _ := by gcongr; exact h_sum_hyp_348 _ (by positivity)
    have hφ : logDef_64 ξ = ξ * (1 + Real.log (1 / ξ)) := by
      unfold logDef_64; rw [one_div, Real.log_inv]; ring
    rw [hφ] at h_eq_hyp_5538
    have e1 : (n : ℝ) * p * (2 * ξ) + n * (ξ * p) * Real.log (1 / ξ) ≤ n * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) := by
      have : 0 ≤ (n : ℝ) * p * ξ * Real.log (1 / ξ) := by positivity
      nlinarith
    have e2 : (n : ℝ) * p * (2 * (ξ * (1 + Real.log (1 / ξ)))) ≤ n * p * (ε / 256) :=
      mul_le_mul_of_nonneg_left h_eq_hyp_5538 (by positivity)
    have matrix_linear_eq_lem_9940 : 0 ≤ (n : ℝ) * p * (Real.log m - Real.log p) := by positivity
    have matrix_linear_eq_lem_662 : 0 ≤ (n : ℝ) * (m * w) := by positivity
    have matrix_linear_eq_lem_8308 : 0 ≤ ε / 256 := by positivity
    nlinarith [mul_nonneg matrix_linear_eq_lem_8308 matrix_linear_eq_lem_9940, mul_nonneg matrix_linear_eq_lem_8308 matrix_linear_eq_lem_662]

theorem sum_mem_of_card_lem_4 {ε θ : ℝ} (hε : 0 < ε) (prop_fld_734 : ε ≤ 1) (hθ : IsLogExistsPred54 ε θ) (s : Finset ℤ) (n : ℕ)
    (hs : s.card = n) (A B C D : ℤ → ℝ) (p m w : ℝ) (h_ne_zero_hyp_1368 : ∀ k ∈ s, 0 ≤ A k) (hB0 : ∀ k ∈ s, 0 ≤ B k)
    (val_fld_5594 : ∀ k ∈ s, 0 ≤ C k) (hD0 : ∀ k ∈ s, 0 ≤ D k) (h_eq_hyp_6110 : ∀ k ∈ s, A k ≤ p) (h_eq_hyp_8532 : ∀ k ∈ s, D k ≤ m)
    (hp0 : 0 ≤ p) (matrix_linear_eq_lem_7668 : p ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ θ) (hC : ∑ k ∈ s, C k ≤ 2 * n * θ * p)
    (hB : ∑ k ∈ s, B k ≤ n * m * w + 2 * n * θ * p) :
    ∑ k ∈ s, (coreArithmeticDef_184 (A k) (B k) + coreArithmeticDef_184 (C k) (D k)) ≤
      ε / 128 * n * (m * logDef_64 (p / m) + m * w) := by
  obtain ⟨h_ne_zero_hyp_2022, h_step_hyp_13438, h_step_hyp_15850, τ, h_le_hyp_8702, -, diff_on_diff_exists_lem_8, hξ, h_eq_hyp_5538⟩ := hθ
  have hN : (0 : ℝ) ≤ n := n.cast_nonneg
  rcases eq_or_lt_of_le hp0 with hp | hp
  · subst hp
    have hA : ∀ k ∈ s, A k = 0 := fun k hk => le_antisymm (h_eq_hyp_6110 k hk) (h_ne_zero_hyp_1368 k hk)
    have hCs : ∑ k ∈ s, C k ≤ 0 := by simpa using hC
    have hC' : ∀ k ∈ s, C k = 0 := fun k hk =>
      le_antisymm ((Finset.single_le_sum val_fld_5594 hk).trans hCs) (val_fld_5594 k hk)
    have hz : ∑ k ∈ s, (coreArithmeticDef_184 (A k) (B k) + coreArithmeticDef_184 (C k) (D k)) = 0 :=
      sum_eq_zero fun k hk => by simp [hA k hk, hC' k hk, coreArithmeticDef_184]
    rw [hz]
    have hm0 : 0 ≤ m := matrix_linear_eq_lem_7668
    simp only [zero_div, logDef_64, zero_mul, sub_zero, mul_zero, zero_add]
    positivity
  · have hm : 0 < m := lt_of_lt_of_le hp matrix_linear_eq_lem_7668
    have hCD := sum_le_of_card_lem_20 s n hs C D val_fld_5594 hD0 h_eq_hyp_8532 h_ne_zero_hyp_2022 h_step_hyp_13438 hp matrix_linear_eq_lem_7668 hC
    have hAB := core_arithmetic_prop_of_log_card_lem_26 s n hs A B h_ne_zero_hyp_1368 hB0 h_eq_hyp_6110 hε prop_fld_734 h_ne_zero_hyp_2022 h_step_hyp_13438 h_le_hyp_8702 diff_on_diff_exists_lem_8 hξ h_eq_hyp_5538 hp matrix_linear_eq_lem_7668 hw0 hw hB
    rw [sum_add_distrib]
    have hM : p ≤ m * logDef_64 (p / m) := by
      have hφ2 : m * logDef_64 (p / m) = p * (1 + (Real.log m - Real.log p)) := by
        unfold logDef_64
        rw [Real.log_div hp.ne' hm.ne']
        field_simp
        ring
      have hL2 : 0 ≤ Real.log m - Real.log p := by
        have := Real.log_le_log hp matrix_linear_eq_lem_7668
        linarith
      rw [hφ2]
      nlinarith
    set M := m * logDef_64 (p / m)
    have h_le_hyp_11278 : 0 ≤ (n : ℝ) * M := mul_nonneg hN (hp.le.trans hM)
    have h1 := mul_le_mul_of_nonneg_right h_step_hyp_15850 h_le_hyp_11278
    have hmw : 0 ≤ (n : ℝ) * (m * w) := by positivity
    nlinarith [h1, h_le_hyp_11278, hmw]

end Corollaries.SumProduct.CoreArithmeticNs944
