module
public import Proofs.WittSubspace.ConvexMeasureNs188CardAbsSum
public import Proofs.MatrixLinear.MatrixLinearNs1536MatrixLinearEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1468
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {X : MatrixLinearNs850 m Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))}
  {φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170} (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ)

theorem convex_measure_eq_lem_1626 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hX : ∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) :
    FilteredRingGrading.ConvexMeasureShiftNs (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => IsCardAbsSumLePred2 ι r α ω) 0)
      (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • sumDef_132 r))).up) := by
  have hk : (∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (((fun _ : Fin (r + 1) => r) l : ℕ) : ℤ)) =
      (r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ) := by
    rw [Finset.smul_sum]
    simp [Finsupp.smul_single]
  have h_mem_hyp_3372 : zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 0 =
      ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 ((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ))).up := by
    rw [← hk]
    exact ConvexMeasureNs1192.sum_eq_lem_462 S ι hφ hU hUI ok hX (fun _ => r)
  show FilteredRingGrading.ConvexMeasureShiftNs (zmodZmodDef_46 S (m + 1) (artinGaloisDef_1596 r (m + 1) (artinGaloisDef_1432 U)) (fun ω α => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 (α : ℕ) : IsSubmoduleIffPred42 p m) ω) 0)
    (ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.core_arithmetic_le_lem_114 (-((r : ℤ) • ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (1 : ℤ)))).up)
  rw [h_mem_hyp_3372, X.matrix_linear_eq_lem_6400]
  exact ConvexMeasureNs826.convex_measure_eq_lem_2072 _ _ (X.core_arithmetic_le_lem_114 _).matrix_linear_eq_lem_3368

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466.ConvexMeasureNs1468
