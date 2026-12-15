import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticNs2616

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82

namespace CoreArithmeticNs3262

theorem abs_le_lem_1172 {y : ℕ} (hy : 20 ≤ y) : (y ^ 2 + 10) * (y + 1) + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 20 * n ^ 2 ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (n ^ 2) hn
      nlinarith [this]
    rw [h2]
    nlinarith [ih, hn, h3]

theorem core_arithmetic_le_lem_612 (q t : ℕ) : coreArithmeticDef_1816 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [coreArithmeticDef_1816, wittSubspaceDef_312, CoreArithmeticNs156.wittSubspaceDef_768, CoreArithmeticNs156.wittSubspaceDef_688, CoreArithmeticNs156.wittSubspaceDef_62, CoreArithmeticNs156.wittSubspaceDef_584]
  ring

theorem core_arithmetic_le_lem_2916 (d : ℕ) {q : ℕ} (t : ℕ) (hq : 3 ≤ q) :
    wittSubspaceDef_336 q t ≤ coreArithmeticDef_1282 d q t ∧ 20 ≤ coreArithmeticDef_1282 d q t := by
  have hl := core_arithmetic_le_lem_612 q t
  have h1 : 6 * q * (t + 1) ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
    nlinarith [Nat.zero_le t, Nat.zero_le q]
  have h2 : 6 * 1 * 4 * 62 ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  simp only [wittSubspaceDef_336, coreArithmeticDef_1282, hl]
  omega

end CoreArithmeticNs3262

theorem core_arithmetic_eq_lem_8576 : CoreArithmeticNs3262 := by
  intro d q t hq hm
  obtain ⟨hr, hy⟩ := CoreArithmeticNs3262.core_arithmetic_le_lem_2916 d t hq
  set y := coreArithmeticDef_1282 d q t with h_step_hyp_12596
  have hd : d ≤ y := by simp only [h_step_hyp_12596, coreArithmeticDef_1282]; omega
  have hm' : coreArithmeticDef_2128 q t ≤ 2 ^ (y + 5) := by
    rw [pow_succ] at hm
    omega
  have h_step_hyp_7434 := CoreArithmeticNs3262.abs_le_lem_1172 hy
  have hsq : wittSubspaceDef_336 q t ^ 2 + 10 ≤ y ^ 2 + 10 := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have mvpoly_poly_tot_deg_le_lem_206 : (wittSubspaceDef_336 q t ^ 2 + 10) * (d + 1) ≤ (y ^ 2 + 10) * (y + 1) :=
    Nat.mul_le_mul hsq (by omega)
  have h_step_hyp_22504 : polynomialRingsDef_356 d q t ≤ 2 ^ (y + 6) := by
    have h5 : 2 ^ (y + 5) = 2 ^ y * 32 := by rw [pow_add]; norm_num
    have core_arithmetic_eq_lem_23628 : 2 ^ (y + 6) = 2 ^ y * 64 := by rw [pow_add]; norm_num
    simp only [polynomialRingsDef_356]
    omega
  calc polynomialRingsDef_356 d q t ^ 4 ≤ (2 ^ (y + 6)) ^ 4 := Nat.pow_le_pow_left h_step_hyp_22504 4
    _ = 2 ^ (4 * y + 24) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (4 * y + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
