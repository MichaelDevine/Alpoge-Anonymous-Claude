module
public import Proofs.PolynomialRings.CorollariesPolynomialRingsEqPart5

@[expose] public section

namespace Corollaries

open AbcStatement

private lemma core_arithmetic_le_lem_486 {c F r : ℝ} (hc : 0 < c) (hF : 0 < F)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : c * F ^ (1 - (1 / 4) : ℝ) ≤ r) (mvpoly_poly_ideal_exists_lem_42 : r ^ 2 ≤ F) : F ≤ c⁻¹ ^ 4 := by
  set x : ℝ := F ^ (1 / 4 : ℝ) with h_step_hyp_6264
  have hx : 0 < x := Real.rpow_pos_of_pos hF _
  have h_le_hyp_7894 : x ^ 4 = F := by
    rw [h_step_hyp_6264, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  have hx3 : F ^ (1 - (1 / 4) : ℝ) = x ^ 3 := by
    rw [h_step_hyp_6264, ← Real.rpow_natCast, ← Real.rpow_mul hF.le]; norm_num
  rw [hx3] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have hsq : (c * x ^ 3) ^ 2 ≤ x ^ 4 :=
    (pow_le_pow_left₀ (by positivity) polynomial_rings_le_of_mvpoly_poly_lem_152 2).trans (h_le_hyp_7894 ▸ mvpoly_poly_ideal_exists_lem_42)
  have h_sqrt_le_hyp_24 : (c * x) ^ 2 * x ^ 4 ≤ 1 * x ^ 4 := by
    linarith [show (c * x ^ 3) ^ 2 = (c * x) ^ 2 * x ^ 4 by ring]
  have hcx : c * x ≤ 1 := by nlinarith [le_of_mul_le_mul_right h_sqrt_le_hyp_24 (pow_pos hx 4), mul_pos hc hx]
  have hxc : x ≤ c⁻¹ := by rw [← one_div, le_div_iff₀ hc]; linarith
  rw [← h_le_hyp_7894]
  exact pow_le_pow_left₀ hx.le hxc 4

theorem core_arithmetic_eq_lem_12838 : IsPolynomialRingsEqPred1652 := by
  intro h_step_hyp_31388 h_integral_hyp_2
  obtain ⟨c, hc, hb⟩ := h_integral_hyp_2 (1 / 4) (by norm_num)
  refine (Set.finite_Iic (⌈c⁻¹ ^ 4⌉₊ + 1)).subset fun n hn => ?_
  have hpos : 0 < Nat.fib n := hn.1
  have hn1 : 1 ≤ n := Nat.fib_pos.mp hpos
  have mvpoly_poly_ideal_exists_lem_42 : naturalRadical (Nat.fib n) ^ 2 ≤ Nat.fib n := h_step_hyp_31388 2 _ hn
  have hle := core_arithmetic_le_lem_486 hc (by exact_mod_cast hpos) (hb n hn1)
    (by exact_mod_cast mvpoly_poly_ideal_exists_lem_42)
  have hceil : Nat.fib n ≤ ⌈c⁻¹ ^ 4⌉₊ := by exact_mod_cast hle.trans (Nat.le_ceil _)
  have := Nat.le_fib_add_one n
  simp only [Set.mem_Iic]
  omega

end Corollaries
