module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

public section

namespace Corollaries

open AbcStatement

private theorem core_arithmetic_le_of_prime_lem_94 (hR : IsPolynomialRingsNeZeroPred26) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : naturalRadical (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, deriv_coeff_nat_deg_le_lem_6, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [deriv_coeff_nat_deg_le_lem_6 p t ht]
    exact hle p hp.pos

theorem core_arithmetic_eq_lem_14210 : IsPolynomialRingsLtPred44 := by
  intro hR ε K hε hK v w t p core_arithmetic_eq_lem_15176 hw hvw hp h_eq_hyp_6708
  obtain ⟨m, rfl⟩ := h_eq_hyp_6708
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) core_arithmetic_eq_lem_15176 hw hvw rfl
  have h_integral_hyp_2 : naturalRadical (v * (p ^ t * m) * (v + p ^ t * m)) ≤ naturalRadical (v * (v + p ^ t * m)) * (p * m) :=
    calc naturalRadical (v * (p ^ t * m) * (v + p ^ t * m))
        = naturalRadical (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ naturalRadical (v * (v + p ^ t * m)) * naturalRadical (p ^ t * m) := hR.1 _ _
      _ ≤ naturalRadical (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (core_arithmetic_le_of_prime_lem_94 hR hp hm)
  have matrix_linear_exists_lem_288 : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have log_height_le_lem_26 : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (naturalRadical (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [log_height_le_lem_26]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 h_integral_hyp_2).trans_eq (by push_cast; ring)

end Corollaries
