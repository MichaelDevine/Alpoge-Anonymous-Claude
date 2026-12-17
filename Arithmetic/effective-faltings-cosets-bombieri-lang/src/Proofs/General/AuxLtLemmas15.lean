module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

private lemma aux_lt_lem_904 {ε K : ℝ} (h : auxDef_6373 ε K) : 0 < K := by
  have h1 := h 1 le_rfl
  by_contra hK
  have : 0 ≤ (30 * (Nat.fib 1 : ℝ) * aux_sym_9553 (Nat.fib 1)) ^ (1 + ε) := by positivity
  simp only [Nat.fib_one, Nat.cast_one, one_pow] at h1 this
  nlinarith

theorem aux_lem_3869 : auxDef_9701 := by
  intro hB δ hδ
  obtain ⟨K, hK⟩ := hB (δ / 2) (by positivity)
  set ε := δ / 2 with hε
  have h_step_30515 := aux_lt_lem_904 hK
  set A : ℝ := 4 * K * 30 ^ (1 + ε) with hA
  have h_step_51935 : 0 < A := by positivity
  have hz : 0 < 1 + ε := by positivity
  refine ⟨A ^ (-(1 + ε)⁻¹), Real.rpow_pos_of_pos h_step_51935 _, fun n hn => ?_⟩
  set F : ℝ := (Nat.fib n : ℝ) with hF
  set R : ℝ := (aux_sym_9553 (Nat.fib n) : ℝ)
  have h_step_37780 : 0 < F := by simpa [hF] using Nat.fib_pos.2 hn
  have aux_sym_2568 : 1 ≤ F := by simpa [hF] using Nat.one_le_iff_ne_zero.2 (Nat.fib_pos.2 hn).ne'
  have h_step_12408 : 0 ≤ R := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) h_step_12408 hz, Real.mul_rpow (by positivity)
    (by positivity), ← Real.rpow_mul h_step_51935.le, ← Real.rpow_mul h_step_37780.le,
    neg_mul, inv_mul_cancel₀ hz.ne', Real.rpow_neg_one]
  have hbound : F ^ (2 : ℝ) ≤ A * F ^ (1 + ε) * R ^ (1 + ε) := by
    have := hK n hn
    rw [Real.mul_rpow (by positivity) h_step_12408, Real.mul_rpow (by norm_num) h_step_37780.le] at this
    rw [Real.rpow_two, hA]
    linarith
  have aux_sym_4200 : (1 - δ) * (1 + ε) ≤ 1 - ε := by rw [hε]; nlinarith
  calc A⁻¹ * F ^ ((1 - δ) * (1 + ε)) ≤ A⁻¹ * F ^ (1 - ε) := by
        gcongr
    _ ≤ R ^ (1 + ε) := by
        rw [inv_mul_le_iff₀ h_step_51935]
        have hsplit : F ^ (2 : ℝ) = F ^ (1 - ε) * F ^ (1 + ε) := by
          rw [← Real.rpow_add h_step_37780]; ring_nf
        have hpos : 0 < F ^ (1 + ε) := Real.rpow_pos_of_pos h_step_37780 _
        nlinarith

end AuxNs3019
