module
public import Proofs.Computability.CoprimeComputableFinset

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

private theorem aux_eq_lem_1741 {d g : ℕ} (hg : 0 < g) (h : d * g ∣ g) : d = 1 := by
  have h1 : d * g ∣ 1 * g := by rwa [one_mul]
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hg h1)

private theorem aux_lem_13733 {a g A d : ℕ} (ha : a = g * A) (hd : d ∣ A) : d * g ∣ a := by
  rw [ha, mul_comm g A]
  exact Nat.mul_dvd_mul_right hd g

theorem aux_lem_24801 : auxDef_3353 := by
  intro N a b a' b' _ ha _ _ _ h
  set g := Nat.gcd (Nat.gcd a b) (Nat.gcd a' b') with h_step_45057
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have h_step_48195 : g ∣ a' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have h_step_502 : g ∣ b' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have aux_sym_10896 : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
  have aux_sym_8738 : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
  have ea' : a' = g * (a' / g) := (Nat.mul_div_cancel' h_step_48195).symm
  have eb' : b' = g * (b' / g) := (Nat.mul_div_cancel' h_step_502).symm
  refine ⟨g, a / g, b / g, a' / g, b' / g, hg, aux_sym_10896, aux_sym_8738, ea', eb', ?_, ?_⟩
  · intro d h_step_8017 h_step_33835 h_step_19871 h_step_17481
    apply aux_eq_lem_1741 hg
    rw [h_step_45057]
    exact Nat.dvd_gcd (Nat.dvd_gcd (aux_lem_13733 aux_sym_10896 h_step_8017) (aux_lem_13733 aux_sym_8738 h_step_33835))
      (Nat.dvd_gcd (aux_lem_13733 ea' h_step_19871) (aux_lem_13733 eb' h_step_17481))
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg N)
    rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← aux_sym_10896, ← aux_sym_8738, ← ea', ← eb']
    exact h

end aux_sym_5167.AuxNs3164.AuxNs3439
