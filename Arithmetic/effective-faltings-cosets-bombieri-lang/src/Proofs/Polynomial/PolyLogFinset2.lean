module
public import Proofs.NumberField.NumberFieldMvpolyPoly86

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open Polynomial aux_sym_4157

theorem aux_lem_3319 : numberFieldPolyCoeffDef_3 := by
  intro F L _ _ _ _ _ P n b ρ hP hn hb hρ
  set Q := P * C P.leadingCoeff⁻¹ with hQ
  have hmonic : Q.Monic := monic_mul_leadingCoeff_inv hP
  have aux_sym_5102 : aeval ρ Q = 0 := by rw [hQ, map_mul, hρ, zero_mul]
  have aux_sym_989 : 0 ≤ b := (aux_sym_6339 _).trans (hb 0)
  have hcoeff (i : ℕ) : ht (Q.coeff i) ≤ 2 * b := by
    rw [hQ, coeff_mul_C]
    calc ht (P.coeff i * P.leadingCoeff⁻¹) ≤ ht (P.coeff i) + ht P.leadingCoeff⁻¹ := aux_sym_8418 _ _
      _ ≤ b + b := by rw [aux_lem_7544]; exact add_le_add (hb i) (hb _)
      _ = 2 * b := by ring
  have hsum : polyFinsetCoeffDef_5 Q ≤ (n + 1) * (2 * b) := by
    calc polyFinsetCoeffDef_5 Q ≤ ∑ _i ∈ Finset.range (Q.natDegree + 1), 2 * b :=
          Finset.sum_le_sum fun i _ ↦ hcoeff i
      _ = (Q.natDegree + 1) * (2 * b) := by simp
      _ ≤ (n + 1) * (2 * b) := by
          gcongr
          rw [hQ, natDegree_mul_leadingCoeff_inv _ hP]
          exact_mod_cast hn
  have aux_sym_5417 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9.trans (by norm_num)).le
  calc ht ρ ≤ polyFinsetCoeffDef_5 Q + Real.log 2 := log_le_of_number_field_poly_lem_2 hmonic aux_sym_5102
    _ ≤ 2 * (n + 1) * b + 1 := by linarith

end AuxNs3019.AuxNs1893
