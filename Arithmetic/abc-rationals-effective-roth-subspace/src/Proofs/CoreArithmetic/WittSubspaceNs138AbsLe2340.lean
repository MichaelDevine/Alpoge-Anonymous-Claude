import Proofs.WittSubspace.WittSubspaceNs138RationalMvpolyPoly66
import Proofs.WittSubspace.WittSubspaceNs626PolynomialRingsEq

section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open Arithmetic2

private theorem abs_le_lem_2340 (N c n : ℕ) : WittSubspaceNs626.polynomial_rings_eq_lem_3634 N c n ≤ 2 * c * (N + 2) ^ n :=
    by
  induction n with
  | zero => simp only [WittSubspaceNs626.polynomial_rings_eq_lem_3634, pow_zero]; omega
  | succ n ih =>
    rw [WittSubspaceNs626.polynomial_rings_eq_lem_3634, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem matrix_linear_le_lem_1968 {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ coreArithmeticDef_1626 a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = coreArithmeticDef_1626 a (N + c) := rfl

private theorem core_arithmetic_le_lem_1364 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) :
    coreArithmeticDef_1626 a b ≤ G' b := by
  obtain ⟨⟨hmono, h_le_hyp_5482⟩, core_arithmetic_le_of_exp_norm_lem⟩ := h
  have coreArithmeticDef_2274 : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (h_le_hyp_5482 x)
  have h_dvd_hyp_98 : b ≤ G^[8] b := Function.id_le_iterate_of_id_le coreArithmeticDef_2274 8 b
  calc coreArithmeticDef_1626 a b ≤ G b := h_le_hyp_5482 b
    _ ≤ G (G^[8] b) := hmono h_dvd_hyp_98
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := core_arithmetic_le_of_exp_norm_lem b

theorem core_arithmetic_eq_lem_8290 : IsWittSubspaceEqPred502 := by
  intro a G G' h N c n hn
  exact ⟨WittSubspaceNs626.polynomial_rings_eq_lem_3634 N c n, (abs_le_lem_2340 N c n).trans ((matrix_linear_le_lem_1968 hn).trans
    (core_arithmetic_le_lem_1364 h _)), WittSubspaceNs626.submodule_coeff_abs_eq_lem_2 N c n⟩

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

end
