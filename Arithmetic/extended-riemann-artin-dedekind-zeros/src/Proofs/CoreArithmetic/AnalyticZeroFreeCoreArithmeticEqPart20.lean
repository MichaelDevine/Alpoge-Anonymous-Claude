module

public import Proofs.CoreArithmetic.AnalyticZeroFreeArtinGaloisEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic298
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 MatrixLinearNs370

open Polynomial in
theorem core_arithmetic_eq_lem_3556 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (v : Fin k) (core_arithmetic_eq_lem_15176 : E.g v 0 1 ≠ 0)
    (a : ℤ) (i : ℕ) : ∀ m e : ℕ, m + i = e →
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : ℚ[X]) m e) (artinGaloisDef_416 E v a e) = artinGaloisDef_416 E v a m := by
  induction i with
  | zero =>
    intro m e h
    subst h
    simp [ConvexMeasureNs2026.MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem]
  | succ i ih =>
    intro m e h
    subst h
    have hp : (X : ℚ[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 (X ^ i) hp, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : ConvexMeasureNs2026.matrixCoeffDef_6 (X : ℚ[X]) m (m + 1) = ConvexMeasureNs2026.matrixDef_328 (1 : ℚ) 0 m := by
      rw [ConvexMeasureNs2026.matrix_coeff_eq_lem_4]; simp
    rw [hl]
    exact core_arithmetic_eq_lem_12148 E v a m (by simpa using core_arithmetic_eq_lem_15176)

open Polynomial in
theorem artin_galois_eq_lem_1186 {A : MatrixLinearNs110} {k : ℕ} (E : MatrixLinearNs110.WittSubspaceNs624 A k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (s : Fin k → ℕ) (n : ℤ)
    {e i : ℕ} (hi : i ≤ e) : coreArithmeticDef_298 i (polyDef_126 E s n e) = polyDef_126 E s n (e - i) := by
  have hc : matrixMatrixDef_262 ℚ (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : ℤ[X]) (e - i) e) = ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : ℚ[X]) (e - i) e := by
    change (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : ℤ[X]) (e - i) e).map (Int.castRingHom ℚ) = _
    rw [ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
    simp
  unfold coreArithmeticDef_298 polyDef_126
  rw [hc, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]
  refine iInf_congr fun v => ?_
  have core_arithmetic_eq_lem_15176 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using this
  exact core_arithmetic_eq_lem_3556 E v core_arithmetic_eq_lem_15176 _ i (e - i) e (Nat.sub_add_cancel hi)

end AnalyticZeroFree
