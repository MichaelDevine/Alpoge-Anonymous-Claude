module
public import Proofs.Computability.CoprimeComputableFinset

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_31710 : coprimeDef_22 := by
  intro N x y z hN hx hy h
  obtain ⟨g, X, Y, hg, hXY, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have aux_sym_6804 : N ≠ 0 := by omega
  have hdvd : g ∣ z := by
    rw [← Nat.pow_dvd_pow_iff aux_sym_6804, ← h, mul_pow, mul_pow]
    exact Dvd.dvd.add (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
  obtain ⟨Z, rfl⟩ := hdvd
  refine ⟨X, Y, Z, Nat.pos_of_mul_pos_right hx, Nat.pos_of_mul_pos_right hy, hXY, ?_⟩
  have h_step_26496 : 0 < g ^ N := pow_pos hg N
  rw [mul_pow, mul_pow, mul_pow, mul_comm (X ^ N), mul_comm (Y ^ N), ← mul_add] at h
  exact Nat.eq_of_mul_eq_mul_left h_step_26496 h

end aux_sym_5167.AuxNs3164.AuxNs3439
