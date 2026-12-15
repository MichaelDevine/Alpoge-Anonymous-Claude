module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixEqCoprimePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2Part2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart16

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace WittSubspaceNs838
open MatrixLinearNs110 ConvexMeasureNs2026 CoreArithmeticNs170.Sub
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {p : ℤ × ℤ}

theorem matrix_linear_eq_zero_of_coprime_lem_2 (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra
  exact not_isCoprime_zero_zero (by rwa [show p.1 = 0 by omega, show p.2 = 0 by omega] at h)

theorem log_abs_eq_lem_34 (h : p.1.natAbs < p.2.natAbs) : ht p = Real.log |(p.2 : ℝ)| := by
  rw [ht, max_eq_right h.le, Nat.cast_natAbs, Int.cast_abs]

theorem matrix_linear_prop_lem_2266 (p : ℤ × ℤ) (j : ℕ) :
    IsAbsMatrixLePred (matrixDef_770 (primeDef p) (j + 1)) (((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j) := by
  intro _ i
  have le : ∀ x : ℤ, x.natAbs ≤ max p.1.natAbs p.2.natAbs → |(x : ℝ)| ≤ (max p.1.natAbs p.2.natAbs : ℕ) :=
    fun x hx => by rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hx
  simp only [matrixDef_770, primeDef, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast, abs_mul, abs_pow, Nat.add_sub_cancel]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_left _ _)) _)
    (pow_le_pow_left₀ (abs_nonneg _) (le _ (le_max_right _ _)) _) (by positivity) (by positivity)).trans_eq ?_
  rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 i.2)]

theorem matrix_linear_le_of_coprime_lem_4 (ν : ConvexMeasureNs A) (h : IsCoprime p.1 p.2) {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.ConvexMeasureNs104 S) :
    d.logSumDef_18 ν (IsAbsExistsPred156 (matrixDef_328 p.2 (-p.1) e) S) ≤ d.logSumDef_18 ν S - ConvexMeasureNs826.matrixLinearDef_900 S * ht p + 2 * coreArithmeticDef_2634 (2 * e + 1) := by
  obtain ⟨s, hs⟩ := matrix_eq_of_coprime_lem h.symm.neg_right e
  have split := d.convex_measure_eq_of_matrix_lem_136 ν hs hS
  have low := d.combinatorics_graph_le_lem_12 hS h
  rw [← Int.cast_neg, ← matrix_eq_lem_198, d.matrix_linear_eq_of_matrix_lem_1194 hS] at low
  linarith

theorem matrix_linear_le_of_coprime_lem_6 (h : IsCoprime p.1 p.2) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.ConvexMeasureNs104 S) :
    d.convex_measure_eq_lem_7024 S (matrixDef_770 p (j + 1)) ≤ j * ht p * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixDef_770 p (j + 1)) S) + 2 * coreArithmeticDef_2634 (j + 2) := by
  have pos : (0 : ℝ) < ((max p.1.natAbs p.2.natAbs : ℕ) : ℝ) ^ j := pow_pos (by exact_mod_cast matrix_linear_eq_zero_of_coprime_lem_2 h) _
  have up := d.matrix_linear_le_of_matrix_lem_64 hS pos (matrix_linear_prop_lem_2266 p j)
  rw [← matrix_linear_eq_lem_1740, d.matrix_linear_eq_of_matrix_lem_1194 hS, Real.log_pow, Fintype.card_fin, Fintype.card_unit] at up
  rw [ht]
  linarith

def toTowerConstants (s : ℚ) (R e : ℕ) : Matrix (Fin (2 * R + 1)) (Fin e) ℚ :=
  fun i j => if (i : ℕ) = 2 * R - j then s ^ (j - 2 * R) else 0

theorem matrix_linear_le_of_abs_lem_8 {s : ℚ} (hs : |s| ≤ 1) (R e : ℕ) : IsAbsMatrixLePred (toTowerConstants s R e) 1 := by
  have hs' : |(s : ℝ)| ≤ 1 := by rw [← Rat.cast_abs]; exact_mod_cast hs
  intro i j
  simp only [toTowerConstants]
  split_ifs
  · rw [Rat.cast_pow, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hs'
  · simp

theorem matrix_linear_le_lem_1148 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) (s : ℚ) (e : ℕ) :
    (sum_eq_of_has_deriv_lem fun j : Fin e => z.step (R - j)).map (toTowerConstants s R e) ≤ matrixDef_310 z R := by
  refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.1 hy
  rw [ConvexMeasureNs2026.matrix_linear_iff_lem_502] at hx
  refine (ConvexMeasureNs2026.matrix_linear_iff_lem_502 _ _).2 fun i => polynomial_rings_mem_lem_578 fun j => ?_
  simp only [toTowerConstants]
  split_ifs with hij
  · refine Submodule.smul_mem _ _ ?_
    by_cases hj : (j : ℕ) ≤ 2 * R
    · have : ((i : ℕ) : ℝ) - R = R - (j : ℕ) := by
        rw [hij, Nat.cast_sub hj]
        push_cast
        ring
      rw [this]
      exact hx j
    · have : (i : ℕ) = 0 := by omega
      rw [this, Nat.cast_zero, zero_sub, hz.2.1]
      exact CoreArithmeticNs170.Sub.submodule_iff_lem_4 _
  · rw [zero_smul]
    exact Submodule.zero_mem _

theorem matrix_linear_eq_lem_9568 {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (R j : ℕ) : matrixDef_770 (a, b) (j + 1) =
    (b ^ j * (a / b) ^ R) • (matrixDef_836 (b / a) R * toTowerConstants (a / b) R (j + 1)) := by
  have hx : a / b ≠ 0 := div_ne_zero ha hb
  ext _ k
  have hk : (k : ℕ) ≤ j := Nat.lt_succ_iff.1 k.2
  simp only [matrixDef_770, Matrix.smul_apply, Matrix.mul_apply, matrixDef_836, toTowerConstants, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single ⟨2 * R - k, by omega⟩ (fun i _ hi => by simp only [ne_eq, Fin.ext_iff] at hi; simp [hi])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte]
  have lhs : a ^ (k : ℕ) * b ^ (j - k) = b ^ j * (a / b) ^ (k : ℕ) := by
    rw [div_pow, show b ^ j = b ^ (k : ℕ) * b ^ (j - k) by rw [← pow_add, Nat.add_sub_cancel' hk]]
    field_simp
  rw [Nat.add_sub_cancel, lhs, ← inv_div a b, inv_zpow', ← zpow_natCast (a / b) R, ← zpow_natCast (a / b) (k - 2 * R),
    ← zpow_natCast (a / b) k, mul_assoc, ← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 2
  omega

theorem log_abs_le_lem_54 (h₀ : p.1 ≠ 0) (h : p.1.natAbs < p.2.natAbs) {z : A.M.F} {R : ℕ} (fin : A.ConvexMeasureReductionNs2 z)
    (hz : ConvexMeasureNs836 z R) {j : ℕ} {S : A.M.Sub (Fin (j + 1))} (hS : A.ConvexMeasureNs104 S)
    (le : S ≤ sum_eq_of_has_deriv_lem fun i : Fin (j + 1) => z.step (R - i)) :
    d.convex_measure_eq_lem_7024 S (matrixDef_770 p (j + 1)) ≤
      (j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)|) * ConvexMeasureNs826.matrixLinearDef_900 (IsAbsExistsPred156 (matrixDef_770 p (j + 1)) S) +
      d.matrixDef_590 (matrixDef_310 z R) (matrixDef_836 (p.2 / p.1) R) (IsAbsExistsPred156 (matrixDef_770 p (j + 1)) S) + 3 * coreArithmeticDef_2634 (2 * R + 1 + (j + 1)) := by
  have h₂ : p.2 ≠ 0 := fun e => by rw [e] at h; simp at h
  have a0 : (p.1 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₀
  have matrix_linear_eq_lem_4104 : (p.2 : ℚ) ≠ 0 := Int.cast_ne_zero.2 h₂
  have small : |(p.1 : ℚ) / p.2| ≤ 1 := by
    rw [abs_div, div_le_one (abs_pos.2 matrix_linear_eq_lem_4104), ← Int.cast_abs, ← Int.cast_abs, Int.cast_le, Int.abs_eq_natAbs,
      Int.abs_eq_natAbs]
    exact_mod_cast h.le
  have q0 : (p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R ≠ 0 := mul_ne_zero (pow_ne_zero _ matrix_linear_eq_lem_4104) (pow_ne_zero _ (div_ne_zero a0 matrix_linear_eq_lem_4104))
  have up := d.core_arithmetic_le_of_matrix_lem_50 (t := matrixDef_836 ((p.2 : ℚ) / p.1) R) (t' := matrixDef_770 (primeDef p) (j + 1)) (convex_measure_ne_zero_lem_138 fin R)
    hS q0 (matrix_linear_le_of_abs_lem_8 small R (j + 1)) ((CoreArithmeticNs170.Sub.matrix_le_lem_6 _ le).trans (matrix_linear_le_lem_1148 hz _ _))
    (by rw [show primeDef p = ((p.1 : ℚ), (p.2 : ℚ)) from rfl, matrix_linear_eq_lem_9568 a0 matrix_linear_eq_lem_4104, sub_self, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]; exact le_top)
  rw [← matrix_linear_eq_lem_1740, d.matrix_linear_eq_of_matrix_lem_1194 hS, Fintype.card_fin, Fintype.card_fin] at up
  have diff_on_diff_exists_lem_8 : Real.log |(((p.2 : ℚ) ^ j * ((p.1 : ℚ) / p.2) ^ R : ℚ) : ℝ)| =
      j * ht p - R * Real.log |((p.2 / p.1 : ℚ) : ℝ)| := by
    have a1 : |(p.1 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₀)
    have mvpoly_poly_eq_lem_1986 : |(p.2 : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 h₂)
    rw [log_abs_eq_lem_34 h]
    push_cast
    rw [abs_mul, abs_pow, abs_pow, abs_div, abs_div, Real.log_mul (pow_ne_zero _ mvpoly_poly_eq_lem_1986) (pow_ne_zero _ (div_ne_zero a1 mvpoly_poly_eq_lem_1986)),
      Real.log_pow, Real.log_pow, Real.log_div a1 mvpoly_poly_eq_lem_1986, Real.log_div mvpoly_poly_eq_lem_1986 a1]
    ring
  rw [diff_on_diff_exists_lem_8] at up
  linarith

theorem matrix_linear_eq_lem_7040 {k : ℕ} (E : WittSubspaceNs624 A k) {v : Fin k} (h : E.submoduleZmodDef_2 v = 1) (e : ℕ) :
    E.polynomialRingsDef_1168 e ≤ sum_eq_of_has_deriv_lem fun j : Fin e => (E.z v).step (E.R v - j) := by
  have hg : E.g v = 1 := by rw [E.cast v, h, matrixMatrixDef_262, Matrix.map_one Int.cast Int.cast_zero Int.cast_one]
  refine (iInf_le _ v).trans ?_
  rw [hg, matrix_det_coeff_ne_zero_lem, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem log_abs_le_lem_158 (R : ℕ) : (2 * R : ℕ) * (5 * coreArithmeticDef_2634 (4 * R + 1)) ≤ 200 * (R : ℝ) ^ 2 * Real.log (2 * R) := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp [coreArithmeticDef_2634]
  have ArtinGaloisNs1956 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have convexMeasureDef_642 : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h_eq_hyp_7516 : 0 ≤ Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) := Real.log_nonneg (by push_cast; linarith)
  have ConvexMeasureNs386 : Real.log (2 * ((4 * R + 1 : ℕ) : ℝ)) ≤ 4 * Real.log (2 * R) := by
    rw [show (4 : ℝ) * Real.log (2 * R) = Real.log ((2 * R) ^ 4) by rw [Real.log_pow]; norm_num]
    refine Real.log_le_log (by positivity) ?_
    push_cast
    nlinarith [mul_le_mul ArtinGaloisNs1956 ArtinGaloisNs1956 zero_le_one (by linarith : (0 : ℝ) ≤ R)]
  simp only [coreArithmeticDef_2634]
  push_cast at h_eq_hyp_7516 ConvexMeasureNs386 ⊢
  nlinarith [mul_le_mul_of_nonneg_left ConvexMeasureNs386 (by positivity : (0 : ℝ) ≤ 10 * R * (4 * R + 1)),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R - 1) (by linarith : (0 : ℝ) ≤ R)) convexMeasureDef_642]

end WittSubspaceNs838
end PlacedTensorLiouville
