module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic772

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

private theorem core_arithmetic_dvd_lem_12 {d g : ℕ} (hg : 0 < g) (h : d * g ∣ g) : d = 1 := by
  have h1 : d * g ∣ 1 * g := by rwa [one_mul]
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hg h1)

private theorem core_arithmetic_dvd_lem_62 {a g A d : ℕ} (ha : a = g * A) (hd : d ∣ A) : d * g ∣ a := by
  rw [ha, mul_comm g A]
  exact Nat.mul_dvd_mul_right hd g

theorem core_arithmetic_eq_lem_19114 : IsCoreArithmeticExistsPred128 := by
  intro N a b a' b' _ ha _ _ _ h
  set g := Nat.gcd (Nat.gcd a b) (Nat.gcd a' b') with h_step_hyp_50890
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have h_le_hyp_13370 : g ∣ a' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have h_dvd_hyp : g ∣ b' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have matrix_linear_eq_lem_13958 : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
  have artin_galois_le_lem_2990 : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
  have ea' : a' = g * (a' / g) := (Nat.mul_div_cancel' h_le_hyp_13370).symm
  have eb' : b' = g * (b' / g) := (Nat.mul_div_cancel' h_dvd_hyp).symm
  refine ⟨g, a / g, b / g, a' / g, b' / g, hg, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, ea', eb', ?_, ?_⟩
  · intro d h_sum_le_hyp_20 h_step_hyp_38314 h_step_hyp_22484 h_step_hyp_19744
    apply core_arithmetic_dvd_lem_12 hg
    rw [h_step_hyp_50890]
    exact Nat.dvd_gcd (Nat.dvd_gcd (core_arithmetic_dvd_lem_62 matrix_linear_eq_lem_13958 h_sum_le_hyp_20) (core_arithmetic_dvd_lem_62 artin_galois_le_lem_2990 h_step_hyp_38314))
      (Nat.dvd_gcd (core_arithmetic_dvd_lem_62 ea' h_step_hyp_22484) (core_arithmetic_dvd_lem_62 eb' h_step_hyp_19744))
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg N)
    rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← matrix_linear_eq_lem_13958, ← artin_galois_le_lem_2990, ← ea', ← eb']
    exact h

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
