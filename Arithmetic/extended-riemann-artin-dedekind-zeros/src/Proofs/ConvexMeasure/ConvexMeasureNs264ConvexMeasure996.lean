module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.MatrixLinear.MatrixLinearNs576ZmodEqLin
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}

variable {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {ℓ : OnePoint (ZMod p) → Node2}
theorem convex_measure_prop_lem_996 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : Node2) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w) := by
  have complex_analytic_eq_lem_858 := (S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)).1
  have h1 := ArtinDedekindLSeries.MatrixLinearNs576.matrix_linear_le_lem_1558 S (ι := ι) h_step_hyp_7150 ha haU w
  have h2 := ArtinDedekindLSeries.MatrixLinearNs576.matrix_linear_le_lem_472 S (ι := ι) h_step_hyp_7150 ha haU w
  have h3 := complex_analytic_eq_lem_858.convex_measure_iff_lem_230 (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w)
  refine FilteredRingGrading.WittSubspacePointsNs4.symm ?_
  rw [complex_analytic_eq_lem_858.polynomial_rings_iff_lem_330]
  change 0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w) _ at h1 h2
  linarith

theorem convex_measure_prop_lem_84 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    {y : W.M.F} (hy : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W y) :
    FilteredRingGrading.WittSubspacePointsNs4 (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) y := by
  obtain ⟨h_eq_hyp_3362, hN, hL⟩ := S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)
  have h_mem_hyp_3538 : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1)) (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) :=
    MatrixLinearNs2396.zmod_eq_lem_348 S h_step_hyp_7150.pf le_rfl
  have h_le_hyp_13008 : ConvexMeasureConeNs14 (S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1))) := by
    rw [MatrixLinearNs2396.matrix_linear_eq_lem_3950 S h_step_hyp_7150.pf]
    exact (MatrixLinearNs2396.matrix_linear_prop_lem_334 (fun l => MatrixLinearNs2396.zmod_eq_lem_256 S h_step_hyp_7150.pf (MatrixLinearNs2396.matrix_linear_eq_lem_8334 l)) (r + 1)).1
  exact (convex_measure_eq_zero_lem_976 (ConvexMeasureNs878.abs_eq_lem_516 h_eq_hyp_3362) ⟨hN, ConvexMeasureNs878.convex_measure_iff_lem_40.2 hL⟩ ⟨h_le_hyp_13008, ConvexMeasureNs878.convex_measure_iff_lem_40.2 h_mem_hyp_3538⟩ hy).1

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264
