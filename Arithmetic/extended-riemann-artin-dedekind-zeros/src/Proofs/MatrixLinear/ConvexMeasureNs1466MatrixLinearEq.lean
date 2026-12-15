module
public import Proofs.ConvexMeasure.ConvexMeasureNs1396MatrixLinearExists
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart4
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints
public import Mathlib.LinearAlgebra.Matrix.Transvection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

private theorem matrix_linear_eq_of_matrix_lem_1346 {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι) (s : R) (w : Matrix ι ι R) :
    transvection a b s * w = w.updateRow a (w a + s • w b) := by
  ext k l
  by_cases hk : k = a
  · subst hk
    simp [Matrix.updateRow_self, Matrix.transvection_mul_apply_same]
  · rw [Matrix.updateRow_ne hk]
    exact Matrix.transvection_mul_apply_of_ne (i := a) (j := b) k l hk s w

private theorem witt_subspace_eq_lem_2210 {n : ℕ} {d : Fin (r + 1) → ℕ → ℝ≥0} (hd : IsConvexMeasureEqZeroPred4 n d) (i : Fin (r + 1)) (j : ℕ) :
    PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun k : Fin n => convexMeasureDef_4 n d (i, k)) j = d i j := by
  rw [← sum_le_lem_560 hd i j, Finset.sum_filter]
  rfl

private theorem matrix_linear_eq_lem_13320 (hξ : IsWittSubspaceEqPred172 S U lam m ξ) {d : Fin (r + 1) → ℕ → ℝ≥0}
    (hd : IsConvexMeasureEqZeroPred4 (m + 1) d) (hrd : ∀ (i : Fin r) (j : ℕ), d i.castSucc j ≤ d i.succ j)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) :
    ξ Z 1 (convexMeasureDef_4 (m + 1) d) = ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) d) := by
  have hQ := matrix_linear_prop_of_matrix_lem_224 r
    (fun M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p) =>
      IsUnit M.det → ξ Z (M * matrixDef_820 r x) (convexMeasureDef_4 (m + 1) d) = ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) d))
    (fun _ => by rw [Matrix.one_mul])
    (fun M i s ih diff_det_eq_of_matrix_lem_6 => by
      have coeff_ne_zero_of_val_lem : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ (i := i)).ne
      have h_dvd_hyp_248 : IsUnit M.det := by
        rwa [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ coeff_ne_zero_of_val_lem, one_mul] at diff_det_eq_of_matrix_lem_6
      have hfr : IsFrame (M * matrixDef_820 r x) :=
        ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem
          (by rw [Matrix.det_mul, poly_matrix_det_eq_lem, mul_one]; exact h_dvd_hyp_248)
      have hs := hξ.2.wittSubspaceDef_454 Z (M * matrixDef_820 r x) (convexMeasureDef_4 (m + 1) d) i.castSucc i.succ 0 s coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hfr
        (fun j => by rw [Nat.add_zero, witt_subspace_eq_lem_2210 hd, witt_subspace_eq_lem_2210 hd]; exact hrd i j)
      rw [pow_zero, one_mul] at hs
      rw [Matrix.mul_assoc, matrix_linear_eq_of_matrix_lem_1346]
      exact hs.trans (ih h_dvd_hyp_248)) (-x)
  have h := hQ (by rw [poly_matrix_det_eq_lem]; exact isUnit_one)
  rw [matrix_eq_lem_2174, neg_add_cancel, matrix_ne_lem_16] at h
  exact h

private theorem matrix_linear_eq_lem_1732 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsConvexMeasureEqZeroPred4 (m + 1) y) (hyf : ∀ (i : Fin r) (j : ℕ), y i.succ j ≤ y i.castSucc j)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) :
    tensorLiouvilleDef_126 (zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω)) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) =
      primePrimeDef_12 p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
  classical
  have hyr : IsConvexMeasureEqZeroPred4 (m + 1) (y ∘ Fin.rev) := ⟨fun i => hy.1 _, fun i j hj => hy.2 _ j hj⟩
  have h_eq_hyp_2206 : ∀ (i : Fin r) (j : ℕ), (y ∘ Fin.rev) i.castSucc j ≤ (y ∘ Fin.rev) i.succ j := by
    intro i j
    simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
    exact hyf (Fin.rev i) j
  have matrix_linear_exists_lem_288 : zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω) = ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) (y ∘ Fin.rev)) := by
    change AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S (m + 1) (convexMeasureDef_830 (y ∘ Fin.rev) U) (fun ω α => Z α ω) = _
    rw [convex_measure_eq_of_zmod_lem_262 S hyr hU hUI IsConvexMeasureExistsPred82, ← hξ.2.base Z _ IsConvexMeasureExistsPred82]
    exact matrix_linear_eq_lem_13320 S hξ hyr h_eq_hyp_2206 IsConvexMeasureExistsPred82 x
  rw [matrix_linear_exists_lem_288, convex_measure_eq_lem_1112 S hU hUI ok hξ hyr hc IsConvexMeasureExistsPred82 x]
  unfold primePrimeDef_12 primeSumPrimeDef
  have h := Equiv.sum_comp Fin.revPerm fun i => AnalyticZeroFree.Cone.matrixMatrixDef_4 p (m + 1) (convexMeasureDef_830 y U i) (convexMeasureDef_830 c U (Fin.rev i))
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

theorem matrix_linear_eq_lem_14134 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam)
    (hξ : IsWittSubspaceEqPred172 S U lam m ξ) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hfc : ConvexMeasureNs1216 p (convexMeasureDef_830 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : IsConvexMeasureEqZeroPred4 (m + 1) y) (hfy : ConvexMeasureNs1216 p (convexMeasureDef_830 y U)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) :
    tensorLiouvilleDef_126 (zmodDef_228 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω)) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) =
      primePrimeDef_12 p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) := by
  by_cases hg : ∃ μ ∈ matrix_linear_eq_lem_80 p, PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U μ ≠ 0
  · obtain ⟨μ, hμ, h_le_hyp_4682⟩ := hg
    refine matrix_linear_eq_lem_1732 S hU hUI ok hξ hc hy (fun i j => ?_) IsConvexMeasureExistsPred82 x
    have h := hfy i j μ hμ
    simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul] at h
    exact le_of_mul_le_mul_right h (pos_iff_ne_zero.2 h_le_hyp_4682)
  · push_neg at hg
    have val_fld_1074 : PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432 U = 0 := by
      funext μ
      by_cases hμU : μ ∈ U
      · exact hg μ (hUI hμU)
      · simp [PlacedTensorLiouville.MatrixLinearNs1650.artinGaloisDef_1432, Set.indicator_of_notMem hμU]
    have hy0 : convexMeasureDef_830 y U = convexMeasureDef_830 (0 : Fin (r + 1) → ℕ → ℝ≥0) U := by
      funext i j
      simp [convexMeasureDef_830, val_fld_1074]
    rw [hy0]
    exact matrix_linear_eq_lem_1732 S hU hUI ok hξ hc ⟨fun _ _ _ _ => le_rfl, fun _ _ _ => rfl⟩
      (fun _ _ => le_rfl) IsConvexMeasureExistsPred82 x

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1466
