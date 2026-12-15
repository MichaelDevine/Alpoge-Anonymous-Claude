module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois416
public import Proofs.CoreArithmetic.AnalyticZeroFreeFrameCoreArithmeticIff
import Proofs.MatrixLinear.PlacedTensorLiouvilleRingPolynomialRingsEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

theorem artin_galois_eq_lem_4498 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (a : ℤ) (e : ℕ) {α β : L}
    (coeff_ne_zero_of_val_lem : α * E.g v 0 1 ≠ β * E.g v 0 0) :
    CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixDef_328 α β e) (artinGaloisDef_416 E v a (e + 1)) = artinGaloisDef_416 E v a e := by
  have hg := E.det v
  have hb : α * (E.g v)⁻¹ 0 1 + β * (E.g v)⁻¹ 1 1 ≠ 0 := by
    have e1 : (E.g v)⁻¹ 0 1 = (E.g v).det⁻¹ * -E.g v 0 1 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    have e2 : (E.g v)⁻¹ 1 1 = (E.g v).det⁻¹ * E.g v 0 0 := by
      rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
      simp
    rw [e1, e2]
    have matrix_linear_eq_lem_9940 : α * ((E.g v).det⁻¹ * -E.g v 0 1) + β * ((E.g v).det⁻¹ * E.g v 0 0) =
        (E.g v).det⁻¹ * (β * E.g v 0 0 - α * E.g v 0 1) := by ring
    rw [matrix_linear_eq_lem_9940]
    exact mul_ne_zero (inv_ne_zero hg) (sub_ne_zero.mpr (Ne.symm coeff_ne_zero_of_val_lem))
  show CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 _ (CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) (e + 1)) (IsCoreArithmeticIffPred90 (E.z v) a (e + 1))) =
    CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) e) (IsCoreArithmeticIffPred90 (E.z v) a e)
  rw [core_arithmetic_eq_of_matrix_det_lem_44 hg, core_arithmetic_eq_lem_21684 _ _ _ _ hb]

open Polynomial in
theorem artin_galois_eq_lem_3724 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (core_arithmetic_eq_lem_15176 : E.g v 0 1 ≠ 0) (a : ℤ) (i : ℕ) :
    ∀ m e : ℕ, m + i = e →
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : L[X]) m e) (artinGaloisDef_416 E v a e) = artinGaloisDef_416 E v a m := by
  induction i with
  | zero =>
    intro m e h_step_hyp_3144
    subst h_step_hyp_3144
    simp [ConvexMeasureNs2026.MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem]
  | succ i ih =>
    intro m e h_step_hyp_3144
    subst h_step_hyp_3144
    have hp : (X : L[X]).natDegree + m ≤ m + 1 := by simp [add_comm]
    rw [pow_succ, ← ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 (X ^ i) hp, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      ih (m + 1) (m + (i + 1)) (by omega)]
    have hl : ConvexMeasureNs2026.matrixCoeffDef_6 (X : L[X]) m (m + 1) = ConvexMeasureNs2026.matrixDef_328 (1 : L) 0 m := by
      rw [ConvexMeasureNs2026.matrix_coeff_eq_lem_4]; simp
    rw [hl]
    exact artin_galois_eq_lem_4498 E v a m (by simpa using core_arithmetic_eq_lem_15176)

open Polynomial in
theorem artin_galois_eq_lem_1186 (E : h.ArtinGaloisNs1830 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (s : Fin k → ℕ) (n : ℤ) {e i : ℕ} (hi : i ≤ e) :
    coreArithmeticDef_298 h i (polyDef_126 E s n e) = polyDef_126 E s n (e - i) := by
  have hc : (toF (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : (𝓞 L)[X]) (e - i) e) : Matrix (Fin e) (Fin (e - i)) L) =
      ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : L[X]) (e - i) e := by
    change (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ i : (𝓞 L)[X]) (e - i) e).map (algebraMap (𝓞 L) L) = _
    rw [ConvexMeasureNs2026.poly_matrix_coeff_eq_lem]
    simp
  unfold coreArithmeticDef_298 polyDef_126
  rw [hc, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]
  refine iInf_congr fun v => ?_
  have core_arithmetic_eq_lem_15176 : E.g v 0 1 ≠ 0 := by
    have := h₀.2 v
    simpa [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using this
  exact artin_galois_eq_lem_3724 E v core_arithmetic_eq_lem_15176 _ i (e - i) e (Nat.sub_add_cancel hi)

end ArtinGaloisNs1896
end AnalyticZeroFree.Field
