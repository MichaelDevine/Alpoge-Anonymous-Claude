module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1192MatrixPrimeAbs
public import Proofs.MatrixLinear.MatrixLinearNs1536MatrixLinearEq
public import Proofs.MatrixLinear.MatrixLinearNs1082MatrixLinearLe

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem sum_eq_lem_1568 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N)
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) :
    FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 0)
        (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 c U) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 1) ∧
      FilteredRingGrading.WittSubspacePointsNs4 (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 0)
        (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
        ((X.core_arithmetic_le_lem_114 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).map hφ).up := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have h_mem_hyp_3372 : zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 0 =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact sum_eq_lem_462 S ι hφ hU hUI ok hX (fun _ => r)
  have hneg : ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).deriv_norm_integral_le_lem_2 := by
    rw [X.matrix_linear_eq_lem_6400]
    rfl
  rw [h_mem_hyp_3372, hneg]
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, hyΦ⟩ := MatrixLinearNs1082.sum_eq_lem_2108 S ι hφ hU hUI ok hX hc
    rw [← hyΦ]
    exact (MatrixLinearNs370.convex_measure_prop_lem_716 φ (hφ Unit)).2 hy
  · exact (MatrixLinearNs370.convex_measure_prop_lem_716 φ (hφ Unit)).2 (X.abs_ne_zero_lem_298 _ _).1

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1192
