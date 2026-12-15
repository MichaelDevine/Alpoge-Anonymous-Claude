module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs794ZmodEq334
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794CoreArithmeticNs48
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open CoreArithmeticNs3666 ConvexMeasureNs2026 CoreArithmeticNs170 ConvexMeasureNs826
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def convexMeasureDef_904 (L : OnePoint K → CoreArithmeticNs2402 M) (c : ℝ≥0) (s : OnePoint K) : CoreArithmeticNs2402 (CombinatoricsGraphNs350 M) :=
  matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 (L s) ⊞₂ c • coeffAbsSumDef M s

section One
variable (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem convex_measure_prop_lem_340 (h : s ≠ s') (c : ℝ≥0) (x : CoreArithmeticNs2402 M) :
    ConvexMeasureNs1122 (c • coeffAbsSumDef M s) (c • coeffAbsSumDef M s') (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 x) :=
  ConvexMeasureNs1122.abs_eq_lem_10 (((combinatorics_graph_eq_lem_1168 hM h).polynomial_rings_iff_lem_330 _).1 (combinatorics_graph_prop_lem_590 hM s s' x)) c

theorem convex_measure_ne_lem_2 (h : s ≠ s') (o : FilteredRingGrading.ConvexMeasureShiftNs (L s) (L s')) : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_904 L c s) (convexMeasureDef_904 L c s') :=
  (convex_measure_eq_zero_lem_826 (convex_measure_eq_zero_lem_706 (combinatorics_graph_eq_lem_1168 hM h) c) ((convex_measure_iff_lem_266 _ _).2 o) (convex_measure_prop_lem_340 hM h c _) (convex_measure_prop_lem_340 hM h c _)).1

theorem convex_measure_prop_lem_1288 (h : s ≠ s') (o : FilteredRingGrading.ConvexMeasureShiftNs (L s) (L s')) {y : CoreArithmeticNs2402 M} (k : FilteredRingGrading.WittSubspacePointsNs4 (L s) (L s') y) :
    FilteredRingGrading.WittSubspacePointsNs4 (convexMeasureDef_904 L c s) (convexMeasureDef_904 L c s') (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 y) :=
  ((convex_measure_ne_lem_2 hM h o).polynomial_rings_iff_lem_330 _).2 <|
    (convex_measure_eq_zero_lem_826 (convex_measure_eq_zero_lem_706 (combinatorics_graph_eq_lem_1168 hM h) c) ((convex_measure_iff_lem_266 _ _).2 o) (convex_measure_prop_lem_340 hM h c _) (convex_measure_prop_lem_340 hM h c _)).2 _
      (convex_measure_prop_lem_340 hM h c y) ((((convex_measure_iff_lem_266 _ _).2 o).polynomial_rings_iff_lem_330 _).1 (convex_measure_prop_lem_716 _ _ o k))

theorem convex_measure_eq_lem_232 (hc : c ≠ 0) (s : OnePoint K) : (convexMeasureDef_904 L c s).schemes_curves_eq_lem_2 = (L s).schemes_curves_eq_lem_2 ∗ IsSumExistsPred70 (c * (1 / 2)) := by
  have prod := FilteredRingGrading.convex_measure_le_lem_822 (x := matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 (L s)) (y := c • coeffAbsSumDef M s) fun a b =>
    core_arithmetic_eq_lem_15414 (abs_exists_lem_88 hM) ⟨_, rfl⟩ ⟨s, _, FilteredRingGrading.convex_measure_eq_lem_7182 hc _ b⟩
  rw [convexMeasureDef_904, FilteredRingGrading.convex_measure_eq_zero_lem_898, prod, matrix_linear_prop_lem_2170, FilteredRingGrading.convex_measure_eq_lem_2496,
    convex_measure_eq_lem_5712 (x := coeffAbsSumDef M s) (convex_measure_eq_zero_lem_174 (L := AbelianHeightsNs22 (CombinatoricsGraphNs350 M)) (core_arithmetic_eq_lem_16452 hM) (core_arithmetic_eq_lem_7882 hM s)) hc]
  rfl

theorem convex_measure_eq_lem_6764 (s : OnePoint K) : dist (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 (L s)) (convexMeasureDef_904 L c s) = c * (1 / 2) := by
  rw [convexMeasureDef_904, convex_measure_le_lem_3588, convex_measure_eq_lem_6884, coeffAbsSumDef, convex_measure_eq_lem_7006 (L := AbelianHeightsNs22 (CombinatoricsGraphNs350 M)) (core_arithmetic_eq_lem_16452 hM) (core_arithmetic_eq_lem_7882 hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_iff_lem_48 {L : OnePoint K → CoreArithmeticNs2402 M} {y : CoreArithmeticNs2402 M} : IsConvexMeasureEqPred28 L y ↔
    FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p (0 : ZMod p))) (L (linear_recurrence_le_lem p (1 : ZMod p))) y ∧
      FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p (0 : ZMod p))) (L (linear_recurrence_le_lem p .infty)) y ∧
        FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p (1 : ZMod p))) (L (linear_recurrence_le_lem p .infty)) y := by
  rw [zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088, IsConvexMeasureEqPred28]

omit [CharP K p] [IsAlgClosed K] in
theorem convex_measure_prop_lem_826 {M' : ConvexMeasureNs826.{0} K} {L : OnePoint K → CoreArithmeticNs2402 M} {L' : OnePoint K → CoreArithmeticNs2402 M'} {y : CoreArithmeticNs2402 M} {y' : CoreArithmeticNs2402 M'}
    (h : ∀ s s', s ≠ s' → FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s')) y → FilteredRingGrading.WittSubspacePointsNs4 (L' (linear_recurrence_le_lem p s)) (L' (linear_recurrence_le_lem p s')) y')
    (k : IsConvexMeasureEqPred28 L y) : IsConvexMeasureEqPred28 L' y' :=
  (zmod_iff_lem_48 p).2 (((zmod_iff_lem_48 p).1 k).imp (h _ _ (by simp)) (And.imp (h _ _ (by simp)) (h _ _ (by simp))))

theorem convex_measure_prop_lem_978 (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (i : ℕ) :
    ConvexMeasureNs512 p (convexMeasureDef_904 L ((p : ℝ≥0) ^ i)⁻¹) where
  matrix_linear_eq_lem_3368 s s' h := convex_measure_ne_lem_2 hM ((linear_recurrence_le_lem p).injective.ne h) (hL.matrix_linear_eq_lem_3368 s s' h)
  injDef_56 s := by
    have ne : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    refine (convex_measure_eq_lem_1072 p (convexMeasureDef_14 K) (fun v => matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 (L v)) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • coeffAbsSumDef M v)
      (linear_recurrence_le_lem p s) (abs_exists_lem_88 hM) (fun v _ a => .gen ⟨_, rfl⟩) fun v _ a => .gen ⟨v, _, FilteredRingGrading.convex_measure_eq_lem_7182 ne _ a⟩).trans ?_
    rw [convex_measure_prop_lem_1358, hL.injDef_56 s, (combinatorics_graph_eq_lem_330 p (combinatorics_graph_prop_lem_1196 p hM) i).injDef_56 s, convexMeasureDef_904]

omit [IsAlgClosed K] in
theorem convex_measure_prop_lem_886 {N P : ConvexMeasureNs826.{0} K} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ∀ A, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A)
    {ψ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170} (hψ : ∀ A, matrixLinearDef_900 (M := P) (ψ.app Unit A) = matrixLinearDef_900 A) (A : M.Sub Unit) :
    matrixLinearDef_900 (M := P) ((ψ.comp φ).app Unit A) = matrixLinearDef_900 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem convex_measure_eq_lem_2868 {N P : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ) (ψ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170) (hψ) (x : CoreArithmeticNs2402 M) :
    matrix_linear_prop_lem_2170 (ψ.comp φ) (convex_measure_prop_lem_886 hφ hψ) x = matrix_linear_prop_lem_2170 ψ hψ (matrix_linear_prop_lem_2170 φ hφ x) := FilteredRingGrading.ext rfl

structure MatrixLinearNs1402 (L : OnePoint K → CoreArithmeticNs2402 M) (r : ℝ) (ν : Measure ℝ) where
  N : ConvexMeasureNs826.{0} K
  mass : N.mass_2 = 1
  φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170
  prop_fld_1122 : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A
  T : OnePoint K → CoreArithmeticNs2402 N
  matrix_linear_eq_lem_12798 : ConvexMeasureNs512 p T
  polynomial_rings_prop_lem_2038 : ∀ s s' y, s ≠ s' → FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s')) y →
    FilteredRingGrading.WittSubspacePointsNs4 (T (linear_recurrence_le_lem p s)) (T (linear_recurrence_le_lem p s')) (matrix_linear_prop_lem_2170 φ prop_fld_1122 y)
  dist_le : ∀ s, dist (T s) (matrix_linear_prop_lem_2170 φ prop_fld_1122 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, FilteredRingGrading.ConvexMeasureNs78 y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).convex_measure_le_lem_8 A)
  law : ∀ s, (T s).schemes_curves_eq_lem_2 = (L s).schemes_curves_eq_lem_2 ∗ ν

variable {p} {L : OnePoint K → CoreArithmeticNs2402 M} {r r' : ℝ} {ν : Measure ℝ}

def MatrixLinearNs1402.mvpoly_poly_eq_lem_20 (hM : M.mass_2 = 1) (hL : ConvexMeasureNs512 p L) : MatrixLinearNs1402 p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.polynomial_rings_eq_lem_6 _
  prop_fld_1122 _ := rfl
  T := L
  matrix_linear_eq_lem_12798 := hL
  polynomial_rings_prop_lem_2038 _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨_, (add_zero (A : ℝ)).symm ▸ FilteredRingGrading.convex_measure_prop_lem_1338 (L s) A, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def MatrixLinearNs1402.computable_eq_lem_30 [SFinite ν] (S : MatrixLinearNs1402 p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    MatrixLinearNs1402 p L r' (ν ∗ IsSumExistsPred70 ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := CombinatoricsGraphNs350 S.N
  mass := core_arithmetic_eq_lem_16452 S.mass
  φ := (zmodDef_404 S.N).comp S.φ
  prop_fld_1122 := convex_measure_prop_lem_886 S.prop_fld_1122 matrix_linear_mem_lem_192
  T := convexMeasureDef_904 S.T ((p : ℝ≥0) ^ i)⁻¹
  matrix_linear_eq_lem_12798 := convex_measure_prop_lem_978 p S.mass S.matrix_linear_eq_lem_12798 i
  polynomial_rings_prop_lem_2038 s s' y ne k := by
    rw [convex_measure_eq_lem_2868 S.φ S.prop_fld_1122 _ matrix_linear_mem_lem_192]
    exact convex_measure_prop_lem_1288 S.mass ((linear_recurrence_le_lem p).injective.ne ne) (S.matrix_linear_eq_lem_12798.matrix_linear_eq_lem_3368 s s' ne) (S.polynomial_rings_prop_lem_2038 s s' y ne k)
  dist_le s := by
    rw [convex_measure_eq_lem_2868 S.φ S.prop_fld_1122 _ matrix_linear_mem_lem_192]
    refine (dist_triangle_left _ _ (matrix_linear_prop_lem_2170 (zmodDef_404 S.N) matrix_linear_mem_lem_192 (S.T s))).trans ?_
    have := (convex_measure_eq_lem_3730 (zmodDef_404 S.N) matrix_linear_mem_lem_192).dist_eq (S.T s) (matrix_linear_prop_lem_2170 S.φ S.prop_fld_1122 (L s))
    exact (add_le_add (convex_measure_eq_lem_6764 S.mass s).le (this.trans_le (S.dist_le s))).trans (by linarith)
  tail s A := by
    obtain ⟨y, hy, sum_ne_zero_of_abs_lem⟩ := S.tail s A
    refine ⟨matrix_linear_prop_lem_2170 (zmodDef_404 S.N) matrix_linear_mem_lem_192 y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • coeffAbsSumDef S.N s,
      (ConvexMeasureNs78.box (ConvexMeasureNs78.convex_measure_prop_lem_10 _ _ _ hy) ((convex_measure_prop_lem_388 _).smul _)).mono (by linarith), (convex_measure_eq_lem_7224 ..).trans ?_⟩
    rwa [dist_self, add_zero, (convex_measure_eq_lem_3730 _ _).dist_eq]
  law s := by
    rw [convex_measure_eq_lem_232 S.mass (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))), S.law,
      Measure.conv_assoc]

variable (p) in
def IsConvexMeasureLtPred44 (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem convex_measure_lt_lem_124 (i₀ n : ℕ) : 0 < IsConvexMeasureLtPred44 p i₀ n := by
  have := (Fact.out : p.Prime).pos
  unfold IsConvexMeasureLtPred44
  positivity

theorem convex_measure_le_lem_1346 (i₀ n : ℕ) : 2 * IsConvexMeasureLtPred44 p i₀ (n + 1) ≤ IsConvexMeasureLtPred44 p i₀ n := by
  have two : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have e : IsConvexMeasureLtPred44 p i₀ n = p * IsConvexMeasureLtPred44 p i₀ (n + 1) := by
    simp only [IsConvexMeasureLtPred44, ← add_assoc, pow_succ]
    push_cast
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right two (convex_measure_lt_lem_124 _ _).le

theorem convex_measure_nonempty_lem_20 (hM : M.mass_2 = 1) (hL : ConvexMeasureNs512 p L) (i₀ n : ℕ) :
    Nonempty (MatrixLinearNs1402 p L (IsConvexMeasureLtPred44 p i₀ 0 - IsConvexMeasureLtPred44 p i₀ n) (IsAbsAbsEqPred6 (IsConvexMeasureLtPred44 p i₀) n)) := by
  induction n with
  | zero => rw [sub_self]; exact ⟨MatrixLinearNs1402.mvpoly_poly_eq_lem_20 hM hL⟩
  | succ n ih =>
    refine ⟨ih.some.computable_eq_lem_30 (i₀ + n) ?_⟩
    change _ + IsConvexMeasureLtPred44 p i₀ n * _ ≤ _
    linarith [convex_measure_le_lem_1346 (p := p) i₀ n]
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
