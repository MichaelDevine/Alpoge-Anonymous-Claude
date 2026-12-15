module

public import Proofs.CoreArithmetic.ConductorCountCoprimeEqZero

@[expose] public section

namespace Corollaries.ConductorCount

open Real

private theorem core_arithmetic_eq_lem_18624 {q : ℝ} (hq : 0 < q) {k m n : ℕ}
    (h : n + 5 * k = 6 * m) : (q ^ k) ^ ((5 : ℝ) / 6) / q ^ m = (q ^ (-(1 : ℝ) / 6)) ^ n := by
  have hy : (q ^ ((1 : ℝ) / 6)) ^ 6 = q := by
    rw [← rpow_natCast, ← rpow_mul hq.le]; norm_num
  have deriv_coeff_nat_deg_le_lem_6 : (q ^ k) ^ ((5 : ℝ) / 6) = (q ^ ((1 : ℝ) / 6)) ^ (5 * k) := by
    rw [← rpow_natCast q k, ← rpow_mul hq.le, ← rpow_natCast _ (5 * k), ← rpow_mul hq.le]
    congr 1
    push_cast
    ring
  have hy0 : 0 < q ^ ((1 : ℝ) / 6) := rpow_pos_of_pos hq _
  rw [deriv_coeff_nat_deg_le_lem_6, neg_div, rpow_neg hq.le, inv_pow]
  nth_rw 2 [← hy]
  rw [← pow_mul, show 6 * m = 5 * k + n by omega, pow_add]
  field_simp

private theorem core_arithmetic_eq_zero_lem_394 {p : ℕ} (hp : (0 : ℝ) < p) {x : ℝ}
    (hx : x = (p : ℝ) ^ (-(1 : ℝ) / 6)) (k : ℕ) :
    IsWittSubspaceEqZeroPred8 p k * ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) =
      if k = 0 then 0 else
        (1 - x ^ 6) ^ 2 * x ^ (k + 6) + (if 5 ≤ k then (1 - x ^ 6) ^ 2 * x ^ (k + 6) else 0) +
        (if k = 1 ∨ k = 2 then (1 - x ^ 6) * x ^ (k + 12)
          else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - x ^ 6) * x ^ (k + 6) else 0) := by
  have core_arithmetic_eq_lem_23628 : 1 / (p : ℝ) = x ^ 6 := by
    rw [hx, ← rpow_natCast, ← rpow_mul hp.le]; norm_num [rpow_neg_one]
  have e1 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) / (p : ℝ) ^ (k + 1) = x ^ (k + 6) := by
    rw [hx]; exact core_arithmetic_eq_lem_18624 hp (by omega)
  have e2 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) / (p : ℝ) ^ (k + 2) = x ^ (k + 12) := by
    rw [hx]; exact core_arithmetic_eq_lem_18624 hp (by omega)
  unfold IsWittSubspaceEqZeroPred8
  rw [core_arithmetic_eq_lem_23628]
  split_ifs <;> simp only [add_mul, zero_mul, div_mul_eq_mul_div, mul_div_assoc, e1, e2]

private theorem core_arithmetic_le_lem_1544 {p : ℕ} (hp : (1 : ℝ) ≤ p) (k : ℕ) :
    0 ≤ IsWittSubspaceEqZeroPred8 p k ∧ IsWittSubspaceEqZeroPred8 p k ≤ 3 / (p : ℝ) ^ (k + 1) := by
  have hinv : 0 ≤ 1 / (p : ℝ) := by positivity
  have hu0 : 0 ≤ 1 - 1 / (p : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hp
  have hu1 : 1 - 1 / (p : ℝ) ≤ 1 := by linarith
  have hP : 0 < (p : ℝ) ^ (k + 1) := by positivity
  have hsq : (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) ≤ 1 / (p : ℝ) ^ (k + 1) := by
    gcongr; exact pow_le_one₀ hu0 hu1
  have matrixLinearDef_1242 : (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) ≤ 1 / (p : ℝ) ^ (k + 1) := by gcongr
  have h_le_hyp_10582 : (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) ≤ 1 / (p : ℝ) ^ (k + 1) :=
    calc (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) ≤ 1 / (p : ℝ) ^ (k + 2) := by gcongr
      _ ≤ 1 / (p : ℝ) ^ (k + 1) := by gcongr; omega
  have n1 : 0 ≤ (1 - 1 / (p : ℝ)) ^ 2 / (p : ℝ) ^ (k + 1) := by positivity
  have polynomial_rings_not_lem_24 : 0 ≤ (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1) := div_nonneg hu0 hP.le
  have convexMeasureDef_106 : 0 ≤ (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2) := div_nonneg hu0 (by positivity)
  have polynomial_rings_le_lem_1608 : 0 ≤ 3 / (p : ℝ) ^ (k + 1) := by positivity
  have h3 : 3 / (p : ℝ) ^ (k + 1) = 1 / (p : ℝ) ^ (k + 1) * 3 := by ring
  unfold IsWittSubspaceEqZeroPred8
  split_ifs <;> constructor <;> linarith

theorem core_arithmetic_le_lem_3736 : IsDerivCoeffNormExistsPred := by
  intro p prop_fld_1748
  have h_lt_hyp_756 : (5 : ℝ) ≤ p := by exact_mod_cast prop_fld_1748
  have hp : (0 : ℝ) < p := by linarith
  set x := (p : ℝ) ^ (-(1 : ℝ) / 6) with hx
  have hx0 : 0 < x := rpow_pos_of_pos hp _
  have h_le_hyp_4202 : x ^ 6 = 1 / (p : ℝ) := by
    rw [hx, ← rpow_natCast, ← rpow_mul hp.le]; norm_num [rpow_neg_one]
  have h_le_hyp_9060 : x ^ 6 ≤ 1 / 5 := by
    rw [h_le_hyp_4202]; exact one_div_le_one_div_of_le (by norm_num) h_lt_hyp_756
  have hx1 : x < 1 := by
    by_contra h
    have := one_le_pow₀ (n := 6) (not_lt.mp h)
    linarith
  have h_abs_hyp_36 := core_arithmetic_eq_zero_lem_394 hp hx
  refine ⟨core_arithmetic_le_lem_1544 (by linarith), ?_, ?_⟩
  · have htail : HasSum (fun k ↦ IsWittSubspaceEqZeroPred8 p (k + 9) * ((p : ℝ) ^ (k + 9)) ^ ((5 : ℝ) / 6))
        (2 * (1 - x ^ 6) ^ 2 * x ^ 15 * (1 - x)⁻¹) := by
      convert (hasSum_geometric_of_lt_one hx0.le hx1).mul_left (2 * (1 - x ^ 6) ^ 2 * x ^ 15)
        using 1
      funext k
      rw [h_abs_hyp_36]
      simp only [show k + 9 ≠ 0 by omega, show 5 ≤ k + 9 by omega,
        show ¬(k + 9 = 1 ∨ k + 9 = 2) by omega,
        show ¬(k + 9 = 4 ∨ k + 9 = 6 ∨ k + 9 = 7 ∨ k + 9 = 8) by omega, ↓reduceIte]
      ring
    rw [← hasSum_nat_add_iff' 9]
    convert htail using 1
    have h_step_hyp_8388 : 1 - x ≠ 0 := (sub_pos.mpr hx1).ne'
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h_abs_hyp_36]
    norm_num
    rw [wittSubspaceDef_958, ← hx, ← h_le_hyp_4202, wittSubspaceDef_358,
      show ((p : ℝ) ^ 2)⁻¹ = (x ^ 6) ^ 2 by rw [h_le_hyp_4202, one_div, inv_pow]]
    field_simp
    ring
  · have h_eq_hyp_2324 : x ^ 5 + x ^ 6 ≤ 1 := by
      have h_step_hyp_48100 : x ^ 10 ≤ x ^ 6 := pow_le_pow_of_le_one hx0.le hx1.le (by norm_num)
      nlinarith
    have h_prod_mem_hyp_4 : 0 ≤ x ^ 8 + x ^ 9 + 2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 3 * x ^ 13 +
        3 * x ^ 14 + x ^ 15 + x ^ 16 := by positivity
    have hu : 0 ≤ 1 - x ^ 6 := by linarith
    rw [wittSubspaceDef_958, ← hx, ← h_le_hyp_4202, wittSubspaceDef_358]
    nlinarith [mul_nonneg (pow_nonneg hx0.le 7) (sub_nonneg.mpr h_eq_hyp_2324), mul_nonneg hu h_prod_mem_hyp_4]

end Corollaries.ConductorCount
