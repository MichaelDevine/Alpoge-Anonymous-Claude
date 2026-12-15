module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearFrameNsFrameMatrixSumMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

theorem convex_measure_eq_lem_1210 (γ : ℝ → ℝ≥0) : convexMeasureDef_56 r 1 γ + convexMeasureDef_56 r 1 γ ∘ Fin.rev = artinGaloisDef_1596 r 1 γ := by
  funext i j μ
  have hi := i.isLt
  simp only [convexMeasureDef_56, artinGaloisDef_1596, Pi.add_apply, Function.comp_apply, Pi.smul_apply, Fin.val_rev]
  rw [← add_nsmul]
  congr 1
  omega

theorem convex_measure_prop_lem_1558 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) {u v : Node2} (huv : Node2.IsSubmoduleIffPred p u ≠ Node2.IsSubmoduleIffPred p v) :
    FilteredRingGrading.ConvexMeasureShiftNs (IsConvexMeasureExistsPred2 S U lam ι r u) (IsConvexMeasureExistsPred2 S U lam ι r v) := by
  have complex_analytic_eq_lem_858 : FilteredRingGrading.ConvexMeasureShiftNs (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) :=
    (S.matrix_linear_prop_lem_890 h_step_hyp_7150 0 (r + 1)).1
  have polynomial_rings_eq_lem_3802 := convex_measure_prop_lem_776 S (r := r) (ι := ι) hW hUo hUI h_step_hyp_7150 u
  have polynomial_rings_eq_lem_418 := convex_measure_prop_lem_776 S (r := r) (ι := ι) hW hUo hUI h_step_hyp_7150 v
  have hsum : IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v ⊞₂ IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) u =
      (r : ℝ≥0) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
    obtain ⟨C, hC, e⟩ := ArtinDedekindLSeries.ConvexMeasureNs188.matrix_det_zmod_eq_lem_14 S (convex_measure_prop_lem_216 hW hUo hUI) (convex_measure_prop_lem_216 hW hUo hUI)
      convex_measure_eq_lem_5950.1 convex_measure_eq_lem_5950.1 convex_measure_eq_lem_6850 huv
    rw [e, convex_measure_eq_lem_1210]
    exact MatrixLinearFrameNs.matrix_linear_eq_of_matrix_det_lem_96 S hW hUo hUI h_step_hyp_7150 hC
  unfold FilteredRingGrading.ConvexMeasureShiftNs IsConvexMeasureExistsPred2
  set N := S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) with hN
  set Z := S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) with IsConvexMeasureExistsPred82
  set A := IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) u with hA
  set B := IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v with hB
  set t : ℝ≥0 := (r : ℝ≥0) / 2 with ht
  have h' : FilteredRingGrading.ConvexMeasureShiftNs (t • N) (t • Z) := complex_analytic_eq_lem_858.symm.smul t
  have h_eq_hyp_2404 : FilteredRingGrading.WittSubspacePointsNs4 (t • N) (t • Z) A := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 complex_analytic_eq_lem_858.symm polynomial_rings_eq_lem_3802 t
  have h_step_hyp_29124 : FilteredRingGrading.WittSubspacePointsNs4 (t • N) (t • Z) B := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_2440 complex_analytic_eq_lem_858.symm polynomial_rings_eq_lem_418 t
  have h_step_hyp_47786 : FilteredRingGrading.WittSubspacePointsNs4 (t • N) (t • Z) (t • N) := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_3640 h'
  calc A ⊞₂ t • N ⊞₂ (B ⊞₂ t • N) = A ⊞₂ t • N ⊞₂ B ⊞₂ t • N :=
        (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_1594 h' (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_6714 h' h_eq_hyp_2404 h_step_hyp_47786) h_step_hyp_29124).symm
    _ = B ⊞₂ A ⊞₂ t • N ⊞₂ t • N := by
        rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090 (A ⊞₂ t • N) B, ← FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_1594 h' h_step_hyp_29124 h_eq_hyp_2404]
    _ = B ⊞₂ A ⊞₂ (t • N ⊞₂ t • N) := FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_1594 h' (FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_eq_lem_6714 h' h_step_hyp_29124 h_eq_hyp_2404) h_step_hyp_47786
    _ = (r : ℝ≥0) • Z ⊞₂ (r : ℝ≥0) • N := by
        rw [hsum, CoreArithmeticNs3666.convex_measure_mem_lem_142, ht, add_halves]
    _ = 0 := by
        rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, show Z ⊞₂ N = 0 from complex_analytic_eq_lem_858, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
