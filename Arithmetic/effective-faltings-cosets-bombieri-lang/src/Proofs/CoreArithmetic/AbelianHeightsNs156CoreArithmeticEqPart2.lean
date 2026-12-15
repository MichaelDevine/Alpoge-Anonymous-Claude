module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open Polynomial AbcStatement

theorem core_arithmetic_eq_lem_2446 : CoeffNatDegAbsStruct := by
  intro F L _ _ _ _ _ P n b ρ hP hn hb hρ
  set Q := P * C P.leadingCoeff⁻¹ with hQ
  have hmonic : Q.Monic := monic_mul_leadingCoeff_inv hP
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : aeval ρ Q = 0 := by rw [hQ, map_mul, hρ, zero_mul]
  have polynomial_rings_eq_lem_496 : 0 ≤ b := (log_height_le_lem_88 _).trans (hb 0)
  have hcoeff (i : ℕ) : ht (Q.coeff i) ≤ 2 * b := by
    rw [hQ, coeff_mul_C]
    calc ht (P.coeff i * P.leadingCoeff⁻¹) ≤ ht (P.coeff i) + ht P.leadingCoeff⁻¹ := log_height_le_lem_132 _ _
      _ ≤ b + b := by rw [log_height_eq_lem_14]; exact add_le_add (hb i) (hb _)
      _ = 2 * b := by ring
  have hsum : coeffNatDegSumDef_6 Q ≤ (n + 1) * (2 * b) := by
    calc coeffNatDegSumDef_6 Q ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), 2 * b :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (Q.natDegree + 1) * (2 * b) := by simp
      _ ≤ (n + 1) * (2 * b) := by
          gcongr
          rw [hQ, natDegree_mul_leadingCoeff_inv _ hP]
          exact_mod_cast hn
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  calc ht ρ ≤ coeffNatDegSumDef_6 Q + Real.log 2 := log_le_lem_1480 hmonic witt_subspace_prop_of_mvpoly_poly_lem_138
    _ ≤ 2 * (n + 1) * b + 1 := by linarith

end Corollaries.AbelianHeightsNs156
