module

public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.WittSubspaceNs208
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem witt_subspace_le_of_abs_sum_lem {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, witt_subspace_le_of_abs_sum_lem hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem witt_subspace_eq_lem_2210 (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin (m + 1) => convexMeasureDef_4 (m + 1) c (i, j)) l = c i l := by
  have h := witt_subspace_le_of_abs_sum_lem (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem witt_subspace_exists_lem_144 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) : ∃ μ ∈ matrix_linear_eq_lem_80 p, 0 < artinGaloisDef_1432 U μ := by
  by_contra coeff_ne_zero_of_val_lem
  push_neg at coeff_ne_zero_of_val_lem
  have h0 : artinGaloisDef_1432 U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (coeff_ne_zero_of_val_lem μ (hUI hμ)) (by positivity)
    · simp [artinGaloisDef_1432, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [primeIntegralPrimeDef] at h

theorem abs_le_of_measurable_lem_14 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hic : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U))
    (i : Fin r) (k : ℕ) :
    PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin (m + 1) => convexMeasureDef_4 (m + 1) c (i.castSucc, j)) (k + 1) ≤
      PlacedTensorLiouville.Heights.core_arithmetic_eq_of_matrix_lem_476 (fun j : Fin (m + 1) => convexMeasureDef_4 (m + 1) c (i.succ, j)) k := by
  rw [witt_subspace_eq_lem_2210 hc, witt_subspace_eq_lem_2210 hc]
  obtain ⟨μ, hμ, hpos⟩ := witt_subspace_exists_lem_144 hUI ok
  have h := hic.2 i k μ hμ
  simp only [convexMeasureDef_830, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

def matrixMatrixDef_132 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p) :=
  Matrix.of fun i l => (p : WittSubspaceNs46 p) ^ ((l : ℕ) - i) * M i l

omit [NeZero p] in
theorem matrix_zmod_prop_lem_4 (i : Fin r) (y : WittSubspaceNs46 p) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)).BlockTriangular id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [NeZero p] in
theorem witt_subspace_eq_of_matrix_lem_90 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hM : M.BlockTriangular id)
    (i : Fin r) (y : WittSubspaceNs46 p) :
    matrixMatrixDef_132 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : WittSubspaceNs46 p) * y) * matrixMatrixDef_132 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [matrixMatrixDef_132, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [matrixMatrixDef_132, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [NeZero p] in
theorem matrix_eq_lem_2534 : matrixMatrixDef_132 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [matrixMatrixDef_132]
  · simp [matrixMatrixDef_132, Matrix.one_apply_ne h]

omit [NeZero p] in
theorem matrix_eq_lem_556 (y : WittSubspaceNs46 p) : matrixMatrixDef_132 (matrixDef_820 r y) = matrixDef_820 r ((p : WittSubspaceNs46 p) * y) := by
  ext i l
  simp only [matrixMatrixDef_132, matrixDef_820, Matrix.of_apply]
  ring

omit [NeZero p] in
theorem witt_subspace_eq_of_matrix_lem_80 (a b : Fin (r + 1)) (t : WittSubspaceNs46 p) (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) :
    transvection a b t * M = M.updateRow a (M a + t • M b) := by
  ext j l
  by_cases hj : j = a
  · subst hj
    simp [transvection_mul_apply_same, updateRow_self]
  · rw [transvection_mul_apply_of_ne (ha := hj), updateRow_ne hj]

omit [NeZero p] in
theorem witt_subspace_prop_of_matrix_lem_10 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)} (hu : M.BlockTriangular id)
    (hd : ∀ j, M j j = 1) (x : WittSubspaceNs46 p) : IsFrame (matrixMatrixDef_132 M * matrixDef_820 r x) := by
  refine WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem ?_
  have hs : (matrixMatrixDef_132 M).BlockTriangular id := fun j l h => by simp only [matrixMatrixDef_132, Matrix.of_apply, hu h, mul_zero]
  rw [Matrix.det_mul, Matrix.det_of_upperTriangular hs, poly_matrix_det_eq_lem]
  simp [matrixMatrixDef_132, hd]

theorem witt_subspace_prop_of_matrix_lem_14 (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hic : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittSubspaceNs46 p)) (i : Fin r) (y : WittSubspaceNs46 p)
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (matrixMatrixDef_132 M * matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) = ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ξ Z (matrixMatrixDef_132 (transvection i.castSucc i.succ y * M) * matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) =
        ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(matrix_zmod_prop_lem_4 i y).mul hu, fun j => ?_, ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have coeff_ne_zero_of_val_lem : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
    have hw := witt_subspace_prop_of_matrix_lem_10 hu hd x
    have hs := hξ.2.wittSubspaceDef_454 Z (matrixMatrixDef_132 M * matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) i.castSucc i.succ 1 y coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 hw
      (fun k => abs_le_of_measurable_lem_14 hUI ok hc hic i k)
    rw [pow_one] at hs
    rw [witt_subspace_eq_of_matrix_lem_90 hu, Matrix.mul_assoc, witt_subspace_eq_of_matrix_lem_80]
    exact hs.trans hm

theorem convex_measure_eq_of_coeff_lem (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hic : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {x x' : WittSubspaceNs46 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) = ξ Z (matrixDef_820 r x') (convexMeasureDef_4 (m + 1) c) := by
  obtain ⟨y, hy⟩ := WittSubspaceNs702.Frames2.WittSubspaceNs530.witt_subspace_eq_zero_of_coeff_lem_4 (x := x' - x) (by
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
      hx, sub_self])
  have hQ := matrix_linear_prop_of_matrix_lem_224 r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ξ Z (matrixMatrixDef_132 M * matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) = ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c))
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j, by rw [matrix_eq_lem_2534, Matrix.one_mul]⟩
    (fun M i t hM => witt_subspace_prop_of_matrix_lem_14 S hUI ok hξ hc hic IsConvexMeasureExistsPred82 x M i t hM) y
  have hx' : x' = (p : WittSubspaceNs46 p) * y + x := by rw [← hy]; ring
  rw [hx', ← matrix_eq_lem_2174, ← matrix_eq_lem_556, hQ.2.2]

end ArtinDedekindLSeries.ConvexMeasureNs188.WittSubspaceNs208
