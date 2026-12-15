module

public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.WittSubspace.WittSubspaceNs208WittSubspaceLe
public import Proofs.MatrixLinear.MatrixLinearNs1526MatrixLinearEq
public import Proofs.MatrixLinear.MatrixLinearBlocksNsBlocksCoreArithmeticLe
public import Proofs.ConvexMeasure.ConvexMeasureNs418ConvexMeasureEq
public import Proofs.WittSubspace.Frames2PointsWittSubspacePoints
public import Proofs.ConvexMeasure.ConvexMeasureNs1460ConvexMeasureMem
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs250Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1396

theorem matrix_linear_exists_of_deriv_nat_deg_lem (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, matrix_linear_exists_of_deriv_nat_deg_lem f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem card_le_of_mvpoly_poly_lem_20 {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (matrix_eq_lem_224 : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [card_le_of_mvpoly_poly_lem_20 (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [matrix_linear_exists_of_deriv_nat_deg_lem f i n hi', matrix_linear_exists_of_deriv_nat_deg_lem g i n hi', matrix_eq_lem_224, hgn, sub_zero, sub_zero]

theorem sum_mem_lem_1954 (n : ℕ) (f g : ℕ → ℝ) (matrix_eq_lem_224 : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g matrix_eq_lem_224 hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1396

namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 Matrix ArtinDedekindLSeries.WittSubspaceNs408

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : MatrixZmodStruct10 W (m + 1)} {Z : Fin (r + 1) → towerBound → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem ConvexMeasureNs1396.coeff_subset_lem (r : ℕ) (x : WittSubspaceNs46 p) : IsFrame (matrixDef_820 r x) :=
  ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2.WittSubspacePointsNs2.witt_subspace_prop_of_matrix_det_lem (by rw [poly_matrix_det_eq_lem]; exact isUnit_one)

theorem convex_measure_eq_of_coeff_lem (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hic : IsConvexMeasureLePred148 p (convexMeasureDef_830 c U)) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {x x' : WittSubspaceNs46 p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) = ξ Z (matrixDef_820 r x') (convexMeasureDef_4 (m + 1) c) :=
  WittSubspaceNs208.convex_measure_eq_of_coeff_lem S hU hUI ok hξ hc hic IsConvexMeasureExistsPred82 hx

theorem convex_measure_eq_lem_2464 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (hfc : ConvexMeasureNs1216 p (convexMeasureDef_830 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsConvexMeasureEqZeroPred4 (m + 1) y) (hfy : ConvexMeasureNs1216 p (convexMeasureDef_830 y U))
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {x : WittSubspaceNs46 p} {v : ℤ} (hxv : IsUnit (x - (v : WittSubspaceNs46 p))) :
    tensorLiouvilleDef_126 (zmodZmodDef_46 S (m + 1) (convexMeasureDef_830 y U) (fun ω α => Z α ω) v) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) =
      primePrimeDef_12 p (m + 1) (convexMeasureDef_830 y U) (convexMeasureDef_830 c U) :=
  MatrixLinearNs2482.convex_measure_eq_lem_2464 S hU hUI ok hξ hc hfc hy hfy IsConvexMeasureExistsPred82 hxv

theorem convex_measure_eq_lem_1112 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : IsConvexMeasureEqZeroPred4 (m + 1) c') (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω)
    (x : WittSubspaceNs46 p) :
    tensorLiouvilleDef_126 (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c')) =
      primeSumPrimeDef p (m + 1) (convexMeasureDef_830 c U) (convexMeasureDef_830 c' U) := by
  rw [hξ.2.gram Z (matrixDef_820 r x) _ _ IsConvexMeasureExistsPred82 (ConvexMeasureNs1396.coeff_subset_lem r x), Fintype.sum_prod_type]
  unfold primeSumPrimeDef
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (convexMeasureDef_4 (m + 1) c (α, j) : ℝ) *
      Heights.matrixMatrixDef_4 (Fin (r + 1)) (m + 1) (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) (α, j) (β, k) * (convexMeasureDef_4 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (convexMeasureDef_4 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) * (convexMeasureDef_4 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Heights.matrixMatrixDef_4, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Heights.matrixMatrixDef_4, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), IsConvexMeasureEqZeroPred4 (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (convexMeasureDef_4 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) * (convexMeasureDef_4 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
    intro j k
    simp only [convexMeasureDef_4]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [ConvexMeasureNs1396.sum_mem_lem_1954 (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [AnalyticZeroFree.Cone.matrixMatrixDef_4, convexMeasureDef_830, AnalyticZeroFree.Cone.ConvexMeasureNs1460.convex_measure_lt_lem_92, AnalyticZeroFree.Cone.ConvexMeasureNs1460.convex_measure_mem_lem_300 hUI,
    AnalyticZeroFree.Cone.ConvexMeasureNs1460.sum_mem_lem_1210]
  rw [Finset.sum_mul]

theorem zmod_eq_lem_324 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (x : WittSubspaceNs46 p) :
    ConvexMeasureStruct116 fun E : towerBound → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c) :=
  (MatrixLinearBlocksNs.zmod_eq_lem_924 S hU hUI ok hξ hc x).1

theorem convex_measure_le_lem_3594 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) {u : W.M.F} (hu : ConvexMeasureNs956 u) :
    0 ≤ tensorLiouvilleDef_126 (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) u := by
  have h := MatrixLinearBlocksNs.zmod_eq_lem_924 S hU hUI ok hξ hc x
  exact convex_measure_le_lem_1746 h.1 h.2 IsConvexMeasureExistsPred82 hu

theorem convex_measure_eq_lem_282 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) :
    ConvexMeasureConeNs2 (fun ω α => Z α ω) (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) := by
  intro g hg
  rw [hξ.2.zmod_eq_lem_226 Z (matrixDef_820 r x) _ g IsConvexMeasureExistsPred82 (ConvexMeasureNs1396.coeff_subset_lem r x)]
  have e : (fun α => convex_measure_eq_lem_1760 g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem convex_measure_le_lem_2932 (hU : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (ok : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (hξ : IsWittSubspaceEqPred172 S U lam m ξ)
    (hc : IsConvexMeasureEqZeroPred4 (m + 1) c) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) (x : WittSubspaceNs46 p) (B : WittSubspaceNs122) :
    -sumPrimeDef_8 p (m + 1) (convexMeasureDef_830 c U) ≤ tensorLiouvilleDef_126 (ξ Z (matrixDef_820 r x) (convexMeasureDef_4 (m + 1) c)) (B.mvpoly_poly_eq_lem_14 W) :=
  ConvexMeasureNs418.convex_measure_le_lem_2932 S hU hUI ok hξ hc IsConvexMeasureExistsPred82 x B

end ArtinDedekindLSeries.ConvexMeasureNs188
