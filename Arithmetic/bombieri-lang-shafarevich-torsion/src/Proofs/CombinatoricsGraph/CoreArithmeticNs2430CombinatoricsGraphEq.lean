import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272
import Proofs.WittSubspace.CoreArithmeticNs2854WittSubspaceMatrix

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace CombinatoricsGraphNs920

theorem combinatorics_graph_eq_of_matrix_prime_lem_2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ζ : SchemesCurvesNs758 W n}
    {ξ : MatrixZmodStruct10 W n} {κ : ℝ} (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → towerBound → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) {w w' : Matrix σ A (WittSubspaceNs46 p)}
    (hw : IsFrame w) (hw' : IsFrame w') (a : σ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (ξ Z w' a) (ξ Z w' a) = norm_integral_eq_of_measurable_lem (ξ Z w a) ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266, hR.gram Z w' a a IsConvexMeasureExistsPred82 hw', hR.gram Z w a a IsConvexMeasureExistsPred82 hw]

theorem sum_le_of_prime_inj_lem {p : ℕ} [Fact p.Prime] (W : MatrixLinearNs370.primeZmodDef_40 p) {k : ℕ}
    {N : Fin k → OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M) (hc : c.ConvexMeasureNs310) (s : OnePoint (MatrixLinearNs370.AlgClosureLoc6 p)) :
    ∑ v, c.convex_measure_le_lem_46 (N v) (u v) - c.matrix_linear_le_lem_12 ≤ tensorLiouvilleDef_126 (primeDef_4 p N u s) (c.convex_measure_eq_lem_120 s) := by
  classical
  have hle := (MatrixLinearNs370.convex_measure_eq_lem_3984 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [ConvexMeasureNs2026.ConvexMeasureNs1422.PolynomialRingsLemmasNs, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have h_step_hyp_26934 := ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_le_lem_186 c (MatrixLinearNs370.submoduleDef p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [MatrixLinearNs370.convex_measure_eq_lem_6696] at h_step_hyp_26934
  unfold primeDef_4
  rw [convex_measure_eq_lem_500]
  linarith

end CombinatoricsGraphNs920

open CombinatoricsGraphNs920 in
theorem combinatorics_graph_eq_lem_6176 : CombinatoricsGraphNs920 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s IsConvexMeasureExistsPred82 hw hinj hI hN hs
  have hK : Function.Injective (fun v => zmodZmodDef_250 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sum_le_of_prime_inj_lem W hK (fun v => ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) c hc.fin (coeffDef_52 s)
  rw [hc.fib] at key
  have IsPolyCoeffNatDegLePred6 := hc.deg
  simp only [combinatorics_graph_eq_of_matrix_prime_lem_2 hR IsConvexMeasureExistsPred82 hw (CoreArithmeticNs2854.WittSubspaceNs660.witt_subspace_prop_of_matrix_inj_lem_6 hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at IsPolyCoeffNatDegLePred6
  linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
