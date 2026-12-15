module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs2780ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs834ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2814ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs820ConvexMeasureMatrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem abs_le_lem_436 {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (ha' : ArtinGaloisNs2378 w sc c B m a') (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) - sumDef_634 m a a'| ≤ sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs2780.abs_le_lem_436 R <;> assumption

theorem card_le_lem_448 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) : norm_integral_eq_of_measurable_lem (R.matrix_linear_exists_lem_470 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  apply ArtinGaloisNs2780.card_le_lem_448 R <;> assumption

theorem card_prop_lem_98 {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a')
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ^ 2 ≤ artinGaloisDef_168 m a a' + sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs2780.card_prop_lem_98 R <;> assumption

theorem artin_galois_le_lem_3030 {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a')
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q X) ≤ √(artinGaloisDef_168 m a a') + sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs2780.artin_galois_le_lem_3030 R <;> assumption

theorem artin_galois_le_lem_3156 {m q : ℕ} [NeZero q] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (ha' : ArtinGaloisNs2378 w sc c B m a')
    (prop_fld_1970 : ArtinGaloisNs2378 w sc c B m (a + a')) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 (a + a') q X) (R.matrix_linear_exists_lem_470 a q X ⊞₂ R.matrix_linear_exists_lem_470 a' q X) ≤ sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs834.artin_galois_le_lem_3156 R <;> assumption

theorem convex_measure_le_lem_38 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} {κ : ℝ≥0} (hκ : κ ≤ 1) (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (h_step_hyp_23748 : ArtinGaloisNs2378 w sc c B m (κ • a)) (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 (κ • a) q X) (κ • R.matrix_linear_exists_lem_470 a q X) ≤ sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs834.convex_measure_le_lem_38 R <;> assumption

theorem sum_le_of_card_lem_22 {ν : Type} [Fintype ν] {m q : ℕ} [NeZero q] {a : ν → ConvexMeasureNs884 L}
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i)) (hs : ArtinGaloisNs2378 w sc c B m (∑ i, a i))
    (core_arithmetic_le_lem_6836 : ∀ s : Finset ν, ArtinGaloisNs2378 w sc c B m (∑ i ∈ s, a i))
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    dist (R.matrix_linear_exists_lem_470 (∑ i, a i) q X) (core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) q X) ≤ sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs834.sum_le_of_card_lem_22 R <;> assumption

theorem artin_galois_le_lem_1428 {m m' q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (ha' : ArtinGaloisNs2378 w sc c B m' a') (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m' q') {X : towerBound → convexMeasureDef_696 w.D q}
    {X' : towerBound → convexMeasureDef_696 w.D q'} (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') :
    -(sc.e * sc.T ^ 2) ≤ tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (R.matrix_linear_exists_lem_470 a' q' X') := by
  apply ArtinGaloisNs2814.artin_galois_le_lem_1428 R <;> assumption

theorem convex_measure_le_of_zmod_lem_148 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hH : H Z ≤ sc.T ^ 2) :
    -(sc.e * sc.T ^ 2) ≤ tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (IsMvpolyPolyIdealEqZeroPred12 w.W Z) := by
  apply ArtinGaloisNs2814.convex_measure_le_of_zmod_lem_148 R <;> assumption

theorem abs_le_lem_1800 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (norm_le_lem_26 : 2 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) :
    |tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (IsMvpolyPolyIdealEqZeroPred12 w.W X) - sumDef_566 m a| ≤ sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs820.abs_le_lem_1800 R <;> assumption

theorem convex_measure_le_of_zmod_lem_84 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) (MatrixLinearNs2220 : WittSubspaceNs122) (hB : norm_integral_eq_of_measurable_lem (MatrixLinearNs2220.top w.W) ^ 2 ≤ sc.T ^ 2) :
    -sumDef_566 m a - sc.e * sc.T ^ 2 ≤ tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (MatrixLinearNs2220.mvpoly_poly_eq_lem_14 w.W) := by
  apply ArtinGaloisNs2814.convex_measure_le_of_zmod_lem_84 R <;> assumption

theorem artin_galois_le_lem_434 {m q : ℕ} [NeZero q] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q)
    {X : towerBound → convexMeasureDef_696 w.D q} (hX : MatrixLinearNs1134 X) {Ω v : ℕ} (h_mem_hyp_2082 : q = Ω * v) (h_step_hyp_61992 : ConvexMeasureNs1540 w sc m Ω) :
    tensorLiouvilleDef_126 (R.matrix_linear_exists_lem_470 a q X) (IsMvpolyPolyIdealEqZeroPred12 w.W fun o => injDef_126 Ω (X o)) ≤ sc.e * sc.T ^ 2 := by
  apply ArtinGaloisNs820.artin_galois_le_lem_434 R <;> assumption

end ArtinDedekindLSeries.ArtinGaloisNs36
