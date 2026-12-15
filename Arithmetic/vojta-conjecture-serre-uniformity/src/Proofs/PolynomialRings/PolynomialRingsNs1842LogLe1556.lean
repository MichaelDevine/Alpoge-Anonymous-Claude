import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.CoreArithmetic.CoreArithmeticNs288LogAbsLe

noncomputable section
namespace Arithmetic2.PolynomialRingsNs1842
open AbcStatement NumberField MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm Arithmetic2.PolynomialRingsNs264 Arithmetic2.DivisorialModels
open CoreArithmeticNs288

namespace PolynomialRingsNs336

variable {g x : ℕ}

theorem log_le_lem_1556 (S : ℕ) : Nat.log 2 ((IsLogPrimeEqPred 1 S : ℕ+) : ℕ) ≤ S * 2 ^ S * S := by
  have e : ((IsLogPrimeEqPred 1 S : ℕ+) : ℕ) = (2 ^ S).factorial ^ S := by
    simp only [IsLogPrimeEqPred, PNat.pow_coe, PNat.mul_coe, PNat.one_coe, one_mul]
    try rfl
  rw [e]
  calc Nat.log 2 ((2 ^ S).factorial ^ S) ≤ Nat.log 2 (2 ^ (S * 2 ^ S * S)) := by
        refine Nat.log_mono_right ?_
        rw [pow_mul, pow_mul]
        exact Nat.pow_le_pow_left (Nat.factorial_le_pow _) S
    _ = S * 2 ^ S * S := Nat.log_pow (by norm_num) _

theorem polynomial_rings_le_lem_494 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : size (depth g) = tower 4 x := by
  rw [depth, hX]
  rfl

theorem tensor_liouville_le_lem_172 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : 10 ^ 15 ≤ x ∧ 4 * g + 2 ≤ x ∧ sumDef_256 (g + 1) 2 ≤ x ∧
    (0 + 11) ^ (2 * 9) ≤ x := by
  subst hX
  have hp : 1 ≤ (g + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)
  · nlinarith
  · rw [sumDef_256, show (1000 * (g + 1 + 1)) ^ 2 = 10 ^ 6 * (g + 2) ^ 2 by ring]
    exact Nat.mul_le_mul_right _ (by norm_num)
  · exact le_trans (by norm_num) (Nat.le_mul_of_pos_right (10 ^ 24) hp)

theorem polynomial_rings_le_lem_1304 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : polynomialRingsDef_732 g ≤ tower 4 (x + 1) := by
  have hc := (tensor_liouville_le_lem_172 hX).2.2.1
  rw [polynomialRingsDef_732, depth, hX]
  have hs : tower 2 x + sumDef_256 (g + 1) 2 ≤ tower 2 (x + 1) :=
    core_arithmetic_le_lem_3702 (h := 1) le_rfl (core_arithmetic_le_lem_5356 hc) le_rfl le_rfl
  exact (abs_eq_lem_236 2 hs).trans_eq (core_arithmetic_le_of_abs_lem_36 2 (x + 1) 2)

theorem matrix_linear_prop_of_poly_inj_lem (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : count_2 g ≤ tower 5 (x + 2) := by
  rw [count_2]
  exact core_arithmetic_le_lem_5130 (core_arithmetic_le_lem_4742 (polynomial_rings_le_lem_1304 hX) le_rfl)

theorem polynomial_rings_le_lem_1298 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (count_2 g + sumDef_256 (count_2 g) 4) ≤ tower 7 (x + 7) := by
  have hc := matrix_linear_prop_of_poly_inj_lem hX
  have h_norm_lt_hyp_10 := (tensor_liouville_le_lem_172 hX).1
  generalize count_2 g = C at hc ⊢
  rw [sumDef_256]
  have val_fld_5610 : C + 1 ≤ tower 5 (x + 3) := core_arithmetic_le_lem_4742 hc (by omega)
  have h_step_hyp_54196 : 1000 ≤ tower 5 x := core_arithmetic_le_lem_5356 (le_trans (by norm_num) h_norm_lt_hyp_10)
  have hm : 1000 * (C + 1) ≤ tower 5 (x + 4) := core_arithmetic_le_lem_2742 h_step_hyp_54196 val_fld_5610 (by omega) (by omega)
  have matrix_linear_eq_zero_lem_508 : 1000 * (C + 1) * (1000 * (C + 1)) ≤ tower 5 (x + 5) := core_arithmetic_le_lem_2742 hm hm (by omega) (by omega)
  have h_le_hyp_3382 : (1000 * (C + 1)) ^ 4 ≤ tower 5 (x + 6) := by
    calc (1000 * (C + 1)) ^ 4 = 1000 * (C + 1) * (1000 * (C + 1)) * (1000 * (C + 1) * (1000 * (C + 1))) := by
          ring
      _ ≤ tower 5 (x + 6) := core_arithmetic_le_lem_2742 matrix_linear_eq_zero_lem_508 matrix_linear_eq_zero_lem_508 (by omega) (by omega)
  have hsum : C + (1000 * (C + 1)) ^ 4 ≤ tower 5 (x + 7) := core_arithmetic_le_lem_3702 hc h_le_hyp_3382 (by omega) (by omega)
  exact (abs_eq_lem_236 2 hsum).trans_eq (core_arithmetic_le_of_abs_lem_36 5 (x + 7) 2)

theorem matrix_linear_le_lem_1804 (hX : 10 ^ 24 * (g + 2) ^ 2 = x) :
    size (depth g) * (size (count_2 g + 1) + Nat.log 2 (polynomialRingsDef_502 g : ℕ) + 3) ≤ tower 8 (x + 12) := by
  have h_norm_lt_hyp_10 := (tensor_liouville_le_lem_172 hX).1
  have hc1 : count_2 g + 1 ≤ tower 5 (x + 3) := core_arithmetic_le_lem_4742 (matrix_linear_prop_of_poly_inj_lem hX) (by omega)
  have h1 : size (count_2 g + 1) ≤ tower 8 (x + 9) :=
    core_arithmetic_le_lem_4664 ((abs_eq_lem_236 2 hc1).trans_eq (core_arithmetic_le_of_abs_lem_36 5 (x + 3) 2)) (by norm_num) (by omega)
  have h2 : Nat.log 2 (polynomialRingsDef_502 g : ℕ) ≤ tower 8 (x + 9) := by
    rw [polynomialRingsDef_502]
    refine (log_le_lem_1556 _).trans ?_
    have hS := polynomial_rings_le_lem_1298 hX
    generalize size (count_2 g + sumDef_256 (count_2 g) 4) = S at hS ⊢
    have val_fld_3424 : S ≤ tower 8 (x + 7) := core_arithmetic_le_lem_4664 hS (by norm_num) le_rfl
    have h_step_hyp_6958 : 2 ^ S ≤ tower 8 (x + 7) := core_arithmetic_le_lem_5130 hS
    have hS2 : S * 2 ^ S ≤ tower 8 (x + 8) := core_arithmetic_le_lem_2742 val_fld_3424 h_step_hyp_6958 (by omega) (by omega)
    exact core_arithmetic_le_lem_2742 hS2 val_fld_3424 (by omega) (by omega)
  have h3 : 3 ≤ tower 8 x := core_arithmetic_le_lem_5356 (le_trans (by norm_num) h_norm_lt_hyp_10)
  have h12 : size (count_2 g + 1) + Nat.log 2 (polynomialRingsDef_502 g : ℕ) ≤ tower 8 (x + 10) :=
    core_arithmetic_le_lem_3702 h1 h2 (by omega) (by omega)
  have hsum : size (count_2 g + 1) + Nat.log 2 (polynomialRingsDef_502 g : ℕ) + 3 ≤ tower 8 (x + 11) :=
    core_arithmetic_le_lem_3702 h12 h3 (by omega) (by omega)
  have hd : size (depth g) ≤ tower 8 (x + 11) := by
    rw [polynomial_rings_le_lem_494 hX]
    exact core_arithmetic_le_lem_4664 le_rfl (by norm_num) (by omega)
  exact core_arithmetic_le_lem_2742 hd hsum (by omega) (by omega)

theorem polynomial_rings_le_lem_684 (hF : WittSubspaceNs66.IsCoreArithmeticLePred296) (hX : 10 ^ 24 * (g + 2) ^ 2 = x) : polynomialRingsDef_674 g ≤ tower 8 (x + 13) := by
  obtain ⟨h_norm_lt_hyp_10, hg, -, hE⟩ := tensor_liouville_le_lem_172 hX
  have hβ := polynomial_rings_le_lem_1304 hX
  have hG := (hF 0).2.1 9 (2 ^ polynomialRingsDef_732 g)
  rw [polynomialRingsDef_674, coreArithmeticDef_1056]
  generalize polynomialRingsDef_732 g = β at hβ hG ⊢
  generalize (0 + 11) ^ (2 * 9) = E at hE hG
  have val_fld_2436 : 0 + 2 ^ β + 2 ≤ 2 ^ (β + 1 + 1) := by
    have e : 2 ^ (β + 1 + 1) = 4 * 2 ^ β := by ring
    have := Nat.one_le_two_pow (n := β)
    omega
  have h_le_hyp_1730 : β + 1 + 1 ≤ tower 4 (x + 3) := core_arithmetic_le_lem_4742 (core_arithmetic_le_lem_4742 hβ le_rfl) le_rfl
  have val_fld_2596 : E ≤ tower 4 x := core_arithmetic_le_lem_5356 hE
  have deriv_coeff_nat_deg_le_lem_6 : (0 + 2 ^ β + 2) ^ E ≤ tower 5 (x + 4) :=
    calc (0 + 2 ^ β + 2) ^ E ≤ (2 ^ (β + 1 + 1)) ^ E := Nat.pow_le_pow_left val_fld_2436 E
      _ = 2 ^ ((β + 1 + 1) * E) := (pow_mul 2 (β + 1 + 1) E).symm
      _ ≤ tower 5 (x + 4) := core_arithmetic_le_lem_5130 (core_arithmetic_le_lem_2742 h_le_hyp_1730 val_fld_2596 (by omega) (by omega))
  have h_step_hyp_18880 := hG.trans deriv_coeff_nat_deg_le_lem_6
  generalize (WittSubspaceNs66.coreArithmeticDef_1626 0)^[9] (2 ^ β) = F at h_step_hyp_18880 ⊢
  have hB : 2 ^ β ≤ tower 5 (x + 1) := core_arithmetic_le_lem_5130 hβ
  have h1 : 2 ^ β * F ≤ tower 5 (x + 5) := core_arithmetic_le_lem_2742 hB h_step_hyp_18880 (by omega) (by omega)
  have h2 : 1 + 2 ^ β * F ≤ tower 5 (x + 6) :=
    core_arithmetic_le_lem_3702 (core_arithmetic_le_lem_5356 (le_trans (by norm_num) h_norm_lt_hyp_10)) h1 (by omega) (by omega)
  have h3 : 2 ^ β * (1 + 2 ^ β * F) ≤ tower 5 (x + 7) := core_arithmetic_le_lem_2742 hB h2 (by omega) (by omega)
  have h4 : g + 1 + 2 ^ β * (1 + 2 ^ β * F) ≤ tower 5 (x + 8) :=
    core_arithmetic_le_lem_3702 (core_arithmetic_le_lem_5356 (by omega : g + 1 ≤ x)) h3 (by omega) (by omega)
  generalize g + 1 + 2 ^ β * (1 + 2 ^ β * F) = p at h4 ⊢
  have h5 : p + 1 ≤ tower 5 (x + 9) := core_arithmetic_le_lem_4742 h4 (by omega)
  have hq : (p + 1) * (p + 1) ≤ tower 5 (x + 10) := core_arithmetic_le_lem_2742 h5 h5 (by omega) (by omega)
  have hq4 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) ≤ tower 5 (x + 11) := core_arithmetic_le_lem_2742 hq hq (by omega) (by omega)
  have h_le_hyp_872 : (p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1) ≤ tower 5 (x + 12) :=
    core_arithmetic_le_lem_2742 hq4 h5 (by omega) (by omega)
  have core_arithmetic_eq_lem_23628 : 10 ^ 15 * (p + 1) ^ 5 ≤ tower 5 (x + 13) :=
    calc 10 ^ 15 * (p + 1) ^ 5 = 10 ^ 15 * ((p + 1) * (p + 1) * ((p + 1) * (p + 1)) * (p + 1)) := by ring
      _ ≤ tower 5 (x + 13) := core_arithmetic_le_lem_2742 (core_arithmetic_le_lem_5356 h_norm_lt_hyp_10) h_le_hyp_872 (by omega) (by omega)
  exact (abs_eq_lem_236 3 core_arithmetic_eq_lem_23628).trans_eq (core_arithmetic_le_of_abs_lem_36 5 (x + 13) 3)

end PolynomialRingsNs336

open PolynomialRingsNs336 in
theorem polynomial_rings_exists_lem_802 : PolynomialRingsNs1842.PolynomialRingsNs336 := by
  intro hF g d c
  obtain ⟨x, hX⟩ : ∃ x, 10 ^ 24 * (g + 2) ^ 2 = x := ⟨_, rfl⟩
  have hc : c ≤ tower 8 (x + 12) := matrix_linear_le_lem_1804 hX
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h_step_hyp_27294 : x + 14 ≤ 10 ^ 25 * (g + 1) ^ 2 := by
      rw [← hX]
      nlinarith [Nat.zero_le (g * g)]
    rw [artinGaloisDef_874]
    exact (core_arithmetic_le_lem_2742 hc (polynomial_rings_le_lem_684 hF hX) (by omega) (by omega)).trans (abs_eq_lem_236 8 h_step_hyp_27294)
  · obtain ⟨m, hM⟩ : ∃ m, 10 ^ 24 * (g + d + 2) ^ 2 = m := ⟨_, rfl⟩
    have hxm : x ≤ m := by
      rw [← hX, ← hM]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have hn : g + 1 + d + 1 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h4 : 10 ^ 4 ≤ m := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    have h_le_hyp_9118 : m + 13 ≤ 10 ^ 25 * (g + d + 1) ^ 2 := by
      rw [← hM]
      nlinarith [Nat.zero_le ((g + d) * (g + d))]
    rw [wittSubspaceDef_220, artinGaloisDef_874]
    generalize g + 1 + d + 1 = n at hn ⊢
    have h1 : n * n ≤ tower 2 (m + 1) := core_arithmetic_le_lem_2742 (core_arithmetic_le_lem_5356 hn) (core_arithmetic_le_lem_5356 hn) (by omega) (by omega)
    have h2 : n * n * n ≤ tower 2 (m + 2) := core_arithmetic_le_lem_2742 h1 (core_arithmetic_le_lem_5356 hn) (by omega) (by omega)
    have h_step_hyp_36490 : 10 ^ 4 * n ^ 3 ≤ tower 2 (m + 3) :=
      calc 10 ^ 4 * n ^ 3 = 10 ^ 4 * (n * n * n) := by ring
        _ ≤ tower 2 (m + 3) := core_arithmetic_le_lem_2742 (core_arithmetic_le_lem_5356       h4) h2 (by omega) (by omega)
    have deriv_coeff_nat_deg_le_lem_6 : 2 ^ (10 ^ 4 * n ^ 3) ≤ tower 4 (m + 3) :=
      core_arithmetic_le_lem_4664 (core_arithmetic_le_lem_5130 h_step_hyp_36490) (by norm_num) le_rfl
    have diff_on_diff_exists_lem_8 : polynomialRingsDef_732 g + 1 ≤ tower 4 (m + 3) := core_arithmetic_le_lem_4742 (polynomial_rings_le_lem_1304 hX) (by omega)
    have hA : 2 ^ (10 ^ 4 * n ^ 3) * (polynomialRingsDef_732 g + 1) ≤ tower 4 (m + 4) :=
      core_arithmetic_le_lem_2742 deriv_coeff_nat_deg_le_lem_6 diff_on_diff_exists_lem_8 (by omega) (by omega)
    have h_step_hyp_49114 : tower 4 (2 ^ (10 ^ 4 * n ^ 3) * (polynomialRingsDef_732 g + 1)) ≤ tower 8 (m + 12) :=
      core_arithmetic_le_lem_4664 ((abs_eq_lem_236 4 hA).trans_eq (core_arithmetic_le_of_abs_lem_36 4 (m + 4) 4)) (by norm_num) (by omega)
    have hc' : c ≤ tower 8 (m + 12) := core_arithmetic_le_lem_4664 hc le_rfl (by omega)
    exact (core_arithmetic_le_lem_2742 hc' h_step_hyp_49114 (by omega) (by omega)).trans (abs_eq_lem_236 8 h_le_hyp_9118)
  · rw [polynomial_rings_le_lem_494 hX]
    exact core_arithmetic_le_lem_5356 (tensor_liouville_le_lem_172 hX).2.1
  · rw [artinGaloisDef_874, artinGaloisDef_770]
    refine abs_eq_lem_236 8 ?_
    have h : (g + 2) ^ 2 + 1 ≤ 10 * (g + 1) ^ 2 := by
      rw [show (g + 2) ^ 2 + 1 = g * g + 4 * g + 5 by ring, show 10 * (g + 1) ^ 2 = 10 * (g * g) + 20 * g + 10 by ring]
      omega
    calc 10 ^ 25 * ((g + 2) ^ 2 + 1) ^ 2 ≤ 10 ^ 25 * (10 * (g + 1) ^ 2) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 10 ^ 27 * (g + 1) ^ 4 := by ring

end Arithmetic2.PolynomialRingsNs1842
