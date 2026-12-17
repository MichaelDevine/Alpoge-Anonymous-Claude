module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481

theorem log_le_lem_835 {aux_sym_9065 R B B₁ κ : ℝ} (hc : 100 ≤ aux_sym_9065) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (h_step_9480 : κ ≤ 1) :
    aux_sym_9065 + aux_sym_9065 * (2 * aux_sym_9065 * R + 4) * Real.log (2 * (2 * aux_sym_9065 * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (aux_sym_9065 * (4 * aux_sym_9065 * R + 10) * Real.log (2 * (4 * aux_sym_9065 * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (aux_sym_9065 * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * aux_sym_9065 ^ 3 * R * Real.log (100 * aux_sym_9065 * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < aux_sym_9065 := by linarith
  have h_step_12408 : 0 < R := by linarith
  have hcR : 100 ≤ aux_sym_9065 * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    intro a
    rw [div_div_eq_mul_div]
    ring
  rw [hrw (2 * aux_sym_9065 * R + 4), hrw (4 * aux_sym_9065 * R + 10), hrw R]
  set D := B + B₁ + 3 with hD
  have aux_sym_5308 : 3 ≤ D := by linarith
  set X := 100 * aux_sym_9065 * R * D / κ with hX
  have hbound : ∀ a : ℝ, 1 ≤ a → 20 * a ≤ 100 * aux_sym_9065 * R →
      0 ≤ Real.log (20 * a * D / κ) ∧ Real.log (20 * a * D / κ) ≤ Real.log X := by
    intro a aux_sym_4153 aux_sym_2090
    have h1 : 1 ≤ 20 * a * D / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    have h2 : 20 * a * D / κ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have h_step_31342 : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have aux_sym_9303 : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ X := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hle
  obtain ⟨h_step_24778, l1⟩ := hbound (2 * aux_sym_9065 * R + 4) (by nlinarith) (by nlinarith)
  obtain ⟨h_step_13178, aux_sym_1247⟩ := hbound (4 * aux_sym_9065 * R + 10) (by nlinarith) (by nlinarith)
  obtain ⟨h_step_1189, aux_sym_2187⟩ := hbound R hR (by nlinarith)
  set L := Real.log X
  set a1 := Real.log (20 * (2 * aux_sym_9065 * R + 4) * D / κ)
  set a2 := Real.log (20 * (4 * aux_sym_9065 * R + 10) * D / κ)
  set a3 := Real.log (20 * R * D / κ)
  have h_step_14446 : L ≤ L ^ 2 := by nlinarith
  have s1 : a1 ^ 2 ≤ L ^ 2 := by nlinarith
  have t0 : aux_sym_9065 ≤ aux_sym_9065 * L ^ 2 := by nlinarith
  have t1 : aux_sym_9065 * (2 * aux_sym_9065 * R + 4) * a1 ^ 2 ≤ aux_sym_9065 * (2 * aux_sym_9065 * R + 4) * L ^ 2 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 : aux_sym_9065 * (4 * aux_sym_9065 * R + 10) * a2 ≤ aux_sym_9065 * (4 * aux_sym_9065 * R + 10) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have aux_sym_9222 : aux_sym_9065 * R * a3 ≤ aux_sym_9065 * R * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcc : 100 * (aux_sym_9065 * R) ≤ aux_sym_9065 * (aux_sym_9065 * R) := mul_le_mul_of_nonneg_right hc (by linarith)
  have aux_sym_8421 : aux_sym_9065 * L ^ 2 * (10 * aux_sym_9065 * R + 2 * R + 25) ≤ aux_sym_9065 * L ^ 2 * (100 * aux_sym_9065 ^ 2 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, aux_sym_9222, aux_sym_8421]

theorem aux_le_lem_524 {aux_sym_9065 E κ δ : ℝ} (hc : 100 ≤ aux_sym_9065) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (h_step_22942 : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((aux_sym_9065 + 1) * E + 3 * δ) + (aux_sym_9065 * E + 3 * δ) + 2 * ((aux_sym_9065 + 1) * κ + 3 * δ) ≤
      10 * aux_sym_9065 * (E + κ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hE, mul_le_mul_of_nonneg_right hc hκ.le]

end aux_sym_9833.Field.AuxNs305.AuxNs3481
