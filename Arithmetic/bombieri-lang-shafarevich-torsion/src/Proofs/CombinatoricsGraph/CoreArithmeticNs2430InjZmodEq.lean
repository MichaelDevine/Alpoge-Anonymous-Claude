import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272
import Proofs.WittSubspace.CoreArithmeticNs2854WittSubspaceMatrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CombinatoricsGraphNs272

variable {p : ℕ} [Fact p.Prime]

theorem inj_zmod_eq_lem {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => zmodZmodDef_250 (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem sum_zmod_le_of_inj_lem {W : MatrixLinearNs370.primeZmodDef_40 p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) :
    dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u s) (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := inj_zmod_eq_lem hN
  refine (MatrixLinearNs370.sum_eq_zero_lem_60 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem witt_subspace_eq_of_matrix_zmod_lem [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n} {ξ : MatrixZmodStruct10 W n} {κ : ℝ}
    (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → towerBound → ZMod (p ^ n)) {w w' : Matrix σ A (WittSubspaceNs46 p)} (a : σ × Fin n → ℝ≥0) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω))
    (hw : IsFrame w) (hw' : IsFrame w') : norm_integral_eq_of_measurable_lem (ξ Z w a) = norm_integral_eq_of_measurable_lem (ξ Z w' a) := by
  have h := hR.gram Z w a a IsConvexMeasureExistsPred82 hw
  have h' := hR.gram Z w' a a IsConvexMeasureExistsPred82 hw'
  rw [CoreArithmeticNs2318.convex_measure_eq_zero_lem_266] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) (CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

end CombinatoricsGraphNs272

open CombinatoricsGraphNs272 in
theorem combinatorics_graph_eq_lem_3764 : CombinatoricsGraphNs272 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  set z : WittSubspaceNs46 p → W.M.F := fun t => ξ Z (matrixMatrixDef_234 top bot t w) a
  set X := norm_integral_eq_of_measurable_lem (ξ Z w a)
  have hX : 0 ≤ X := CoreArithmeticNs2318.convex_measure_eq_zero_lem_728 _
  have hzs : norm_integral_eq_of_measurable_lem (z s) = X :=
    witt_subspace_eq_of_matrix_zmod_lem hR Z a IsConvexMeasureExistsPred82 (CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 hinj s hw) hw
  have hex := hE Z w a top bot k N s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  have hd := sum_zmod_le_of_inj_lem hN u (fun v => z (N v : WittSubspaceNs46 p)) (coeffDef_52 s)
  have hip := convex_measure_le_lem_66 (z s) (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) (fun v => z (N v : WittSubspaceNs46 p)) (coeffDef_52 s))
    (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s))
  rw [convex_measure_eq_lem_500 (z s), convex_measure_eq_lem_500 (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittSubspaceNs46 p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : WittSubspaceNs46 p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittSubspaceNs46 p))) - sumDef_164 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold sumDef_164 at hex ⊢
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
