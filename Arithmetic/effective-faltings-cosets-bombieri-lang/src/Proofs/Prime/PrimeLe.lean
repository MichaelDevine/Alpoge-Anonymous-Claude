module
public import Proofs.Polynomial.PolyZmodPrime3

public section

namespace AuxNs3019

open aux_sym_4157

private theorem le_of_prime_lem_81 (hR : auxDef_6523) {p t m : ℕ} (hp : p.Prime)
    (hm : 0 < m) : aux_sym_9553 (p ^ t * m) ≤ p * m := by
  obtain ⟨hmul, aux_sym_5406, hle, -⟩ := hR
  refine (hmul _ _).trans (Nat.mul_le_mul ?_ (hle m hm))
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [pow_zero]
    exact (hle 1 one_pos).trans hp.one_le
  · rw [aux_sym_5406 p t ht]
    exact hle p hp.pos

theorem aux_lem_18410 : auxDef_3683 := by
  intro hR ε K hε hK v w t p aux_sym_6589 hw hvw hp h_step_38512
  obtain ⟨m, rfl⟩ := h_step_38512
  have hm : 0 < m := Nat.pos_of_mul_pos_left hw
  have habc := hK v (p ^ t * m) (v + p ^ t * m) aux_sym_6589 hw hvw rfl
  have h_step_3470 : aux_sym_9553 (v * (p ^ t * m) * (v + p ^ t * m)) ≤ aux_sym_9553 (v * (v + p ^ t * m)) * (p * m) :=
    calc aux_sym_9553 (v * (p ^ t * m) * (v + p ^ t * m))
        = aux_sym_9553 (v * (v + p ^ t * m) * (p ^ t * m)) := by rw [mul_right_comm]
      _ ≤ aux_sym_9553 (v * (v + p ^ t * m)) * aux_sym_9553 (p ^ t * m) := hR.1 _ _
      _ ≤ aux_sym_9553 (v * (v + p ^ t * m)) * (p * m) :=
        Nat.mul_le_mul_left _ (le_of_prime_lem_81 hR hp hm)
  have aux_sym_2202 : (p : ℝ) ^ t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have aux_sym_2075 : ((p ^ t * m : ℕ) : ℝ) / (p : ℝ) ^ t = m := by
    push_cast
    field_simp
  have hK0 : 0 ≤ K := by
    by_contra h
    have hneg : K * (aux_sym_9553 (v * (p ^ t * m) * (v + p ^ t * m)) : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hpos : (0 : ℝ) < ((v + p ^ t * m : ℕ) : ℝ) := by positivity
    linarith
  rw [aux_sym_2075]
  refine habc.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ (by linarith)) hK0)
  exact (Nat.cast_le.2 h_step_3470).trans_eq (by push_cast; ring)

end AuxNs3019
