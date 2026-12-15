module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprime
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace WittSubspaceNs838
open MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {p : ℤ × ℤ}

theorem matrix_linear_eq_zero_of_coprime_lem_2 (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem log_abs_eq_lem_34 (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem matrix_linear_prop_lem_2266 (p : ℤ × ℤ) (j : ℕ) :
    IsAbsMatrixLePred (matrixDef_770 (primeDef p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := fun _ i => by
  have h₁ : |(p.1 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_left _ _
  have h₂ : |(p.2 : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast le_max_right _ _
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [matrixDef_770, primeDef, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow]
  gcongr

theorem matrix_linear_le_of_coprime_lem_4 (ν : ConvexMeasureNs A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) :
    d.logSumDef_18 ν (IsAbsExistsPred156 (matrixDef_328 p.2 (-p.1) e) S) ≤ d.logSumDef_18 ν S - ConvexMeasureNs826.matrixLinearDef_900 S * ht p + 2 * coreArithmeticDef_2634 (2 * e + 1) := by
  obtain ⟨s, hs⟩ := matrix_eq_of_coprime_lem h.symm.neg_right e
  have div := d.combinatorics_graph_le_lem_12 hS h
  rw [← Int.cast_neg, ← matrix_eq_lem_198, d.matrix_linear_eq_of_matrix_lem_1194 hS, d.convex_measure_eq_of_matrix_lem_136 ν hs hS] at div
  linarith

theorem matrix_linear_le_of_coprime_lem_6 (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.ConvexMeasureNs104 S) :
    d.convex_measure_eq_lem_7024 S (matrixDef_770 p (j + 1)) ≤ j * ht p * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixDef_770 p (j + 1)) S) + 2 * coreArithmeticDef_2634 (j + 2) := by
  have pos : (0 : ℝ) < (max p.1.natAbs p.2.natAbs : ℕ) := by exact_mod_cast matrix_linear_eq_zero_of_coprime_lem_2 h
  have K := d.matrix_linear_le_of_matrix_lem_64 hS (pow_pos pos j) (matrix_linear_prop_lem_2266 p j)
  rw [← matrix_linear_eq_lem_1740, d.matrix_linear_eq_of_matrix_lem_1194 hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at K
  rw [ht]
  linarith

def toTowerConstants (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem matrix_linear_le_of_abs_lem_8 {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : IsAbsMatrixLePred (toTowerConstants s R e) 1 := fun i j => by
  rw [toTowerConstants]
  split_ifs
  · exact_mod_cast (abs_pow s _).trans_le (pow_le_one₀ (abs_nonneg s) hs)
  · simp

theorem matrix_linear_le_lem_1148 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) (s : ℚ) (e : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin e => z.step (R - j)).map (toTowerConstants s R e) ≤ matrixDef_310 z R := by
  rintro _ ⟨x, hx, rfl⟩
  refine (matrix_linear_iff_lem_502 _ _).2 fun i => polynomial_rings_mem_lem_578 fun j => ?_
  rw [toTowerConstants]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    rcases le_total (j : ℕ) (2 * R) with hj | hj
    · rw [h, Nat.cast_sub hj, show ((2 * R : ℕ) : ℝ) - j - R = R - j by push_cast; ring]
      exact (matrix_linear_iff_lem_502 _ _).1 hx j
    · rw [h, Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_sub, hz.2.1]
      exact submodule_iff_lem_4 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem matrix_linear_eq_lem_9568 {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : matrixDef_770 (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (matrixDef_836 (b / a) R * toTowerConstants (a / b) R (j + 1)) := by
  ext u i
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have hs : a / b ≠ 0 := div_ne_zero ha hb
  have entry : (matrixDef_836 (b / a) R * toTowerConstants (a / b) R (j + 1)) u i = (a / b) ^ ((i : ℤ) - R) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single ⟨2 * R - i, by omega⟩
      (fun l _ hl => by rw [toTowerConstants, ite_eq_right fun e => hl (Fin.ext e), mul_zero]) (by simp),
      matrixDef_836, toTowerConstants, ite_eq_left rfl, ← inv_div a b, inv_zpow', ← zpow_natCast, ← zpow_add₀ hs]
    congr 1
    simp only
    omega
  rw [Matrix.smul_apply, entry, smul_eq_mul, mul_assoc, ← zpow_natCast (a / b) R, ← zpow_add₀ hs, add_sub_cancel,
    zpow_natCast, matrixDef_770, add_tsub_cancel_right, div_pow, pow_sub₀ _ hb hi]
  ring

theorem log_abs_le_lem_54 (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.ConvexMeasureReductionNs2 z)
    (hz : ConvexMeasureNs836 z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.ConvexMeasureNs104 S)
    (le : S ≤ sum_eq_of_has_deriv_lem fun i : Fin (j + 1) => z.step (R - i)) :
    d.convex_measure_eq_lem_7024 S (matrixDef_770 p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixDef_770 p (j + 1)) S) +
      d.matrixDef_590 (matrixDef_310 z R) (matrixDef_836 (p.2 / p.1) R) (IsAbsExistsPred156 (matrixDef_770 p (j + 1)) S) + 3 * coreArithmeticDef_2634 (2 * R + 1 + (j + 1)) := by
  have ha : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have hb : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have hs : |(p.1 / p.2 : ℚ)| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 hb), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le,
      ← Int.natCast_natAbs, ← Int.natCast_natAbs, Nat.cast_le]
    exact h.le
  have inf := d.core_arithmetic_le_of_matrix_lem_50 (convex_measure_ne_zero_lem_138 fin R) hS (t := matrixDef_836 (p.2 / p.1) R) (t' := matrixDef_770 (primeDef p) (j + 1))
    (mul_ne_zero (pow_ne_zero j hb) (pow_ne_zero R (div_ne_zero ha hb))) (matrix_linear_le_of_abs_lem_8 hs R _)
    ((matrix_le_lem_6 _ le).trans (matrix_linear_le_lem_1148 hz _ _))
    (by rw [← matrix_linear_eq_lem_9568 ha hb, primeDef, sub_self, matrix_abs_lt_lem]; exact le_top)
  have log : Real.log |((p.2 ^ j * (p.1 / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have ha' : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (p.2 : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    simp only [log_abs_eq_lem_34 h, Real.log_abs, Real.log_mul (pow_ne_zero j hb') (pow_ne_zero R (div_ne_zero ha' hb')),
      Real.log_pow, Real.log_div ha' hb', Real.log_div hb' ha']
    ring
  rw [log, ← matrix_linear_eq_lem_1740, d.matrix_linear_eq_of_matrix_lem_1194 hS, Fintype.card_fin, Fintype.card_fin] at inf
  linarith

theorem matrix_linear_eq_lem_7040 {k : ℕ} (E : WittSubspaceNs624 A k) {v : Fin k} (h : E.submoduleZmodDef_2 v = 1) (e : ℕ) :
    E.polynomialRingsDef_1168 e ≤ sum_eq_of_has_deriv_lem fun j : Fin e => (E.z v).step (E.R v - j) := by
  refine (iInf_le _ v).trans_eq ?_
  rw [E.cast, ← matrix_mem_lem_134, h, matrix_det_coeff_ne_zero_lem, matrixMatrixDef_262, Matrix.map_one _ Int.cast_zero Int.cast_one, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem log_abs_le_lem_158 (R : ℕ) : (2 * R : ℕ) * (5 * coreArithmeticDef_2634 (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases R.eq_zero_or_pos with rfl | hR
  · simp
  have h : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h₁ : Real.log (2 * (4 * R + 1)) ≤ 4 * Real.log (2 * R) := by
    have : (R : ℝ) ≤ R ^ 4 := le_self_pow₀ h (by norm_num)
    calc Real.log (2 * (4 * R + 1)) ≤ Real.log ((2 * R) ^ 4) := Real.log_le_log (by positivity) (by linarith)
      _ = 4 * Real.log (2 * R) := by rw [Real.log_pow]; norm_num
  have h₂ : coreArithmeticDef_2634 (4 * R + 1) ≤ 5 * R * (4 * Real.log (2 * R)) := by
    rw [coreArithmeticDef_2634, show ((4 * R + 1 : ℕ) : ℝ) = 4 * R + 1 by push_cast; ring]
    exact mul_le_mul (by linarith) h₁ (Real.log_nonneg (by linarith)) (by positivity)
  push_cast
  nlinarith

end WittSubspaceNs838
end PlacedTensorLiouville
