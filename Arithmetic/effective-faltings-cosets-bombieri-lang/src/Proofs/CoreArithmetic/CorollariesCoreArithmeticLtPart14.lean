module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_lt_lem_620 {ε K : ℝ} (h : IsPolynomialRingsLePred88 ε K) : 0 < K := by
  have h1 := h 1 le_rfl
  by_contra hK
  have : 0 ≤ (30 * (Nat.fib 1 : ℝ) * naturalRadical (Nat.fib 1)) ^ (1 + ε) := by positivity
  simp only [Nat.fib_one, Nat.cast_one, one_pow] at h1 this
  nlinarith

theorem core_arithmetic_eq_lem_2916 : IsPolynomialRingsExistsPred350 := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB (δ / 2) (by positivity)
  set ε := δ / 2 with hε
  have h_ideal_norm_ideal_lt_hyp_12 := core_arithmetic_lt_lem_620 hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have h_ne_zero_hyp_1938 : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos h_ne_zero_hyp_1938 _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (naturalRadical (Nat.fib n) : ℝ)
  have h_lt_hyp_1550 : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have val_fld_1424 : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have h_step_hyp_14068 : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) h_step_hyp_14068 hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul h_ne_zero_hyp_1938.le, ← Real.rpow_mul h_lt_hyp_1550.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) h_step_hyp_14068, Real.mul_rpow (by norm_num) h_lt_hyp_1550.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have matrix_linear_eq_lem_5150 : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ h_ne_zero_hyp_1938]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add h_lt_hyp_1550]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos h_lt_hyp_1550 _
        nlinarith

end Corollaries
