module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

theorem core_arithmetic_eq_lem_24550 : IsCoprimeExistsPred30 := by
  intro N x y z hN hx hy h
  obtain ⟨g, X, Y, hg, hXY, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left y hx)
  have val_fld_4070 : N ≠ 0 := by omega
  have hdvd : g ∣ z := by
    rw [← Nat.pow_dvd_pow_iff val_fld_4070, ← h, mul_pow, mul_pow]
    exact Dvd.dvd.add (Dvd.intro_left _ rfl) (Dvd.intro_left _ rfl)
  obtain ⟨Z, rfl⟩ := hdvd
  refine ⟨X, Y, Z, Nat.pos_of_mul_pos_right hx, Nat.pos_of_mul_pos_right hy, hXY, ?_⟩
  have h_le_hyp_7400 : 0 < g ^ N := pow_pos hg N
  rw [mul_pow, mul_pow, mul_pow, mul_comm (X ^ N), mul_comm (Y ^ N), ← mul_add] at h
  exact Nat.eq_of_mul_eq_mul_left h_le_hyp_7400 h

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
