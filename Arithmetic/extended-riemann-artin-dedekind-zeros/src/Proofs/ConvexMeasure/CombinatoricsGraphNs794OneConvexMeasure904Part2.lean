module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs794ZmodEq334Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794CoreArithmeticNs48Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs826IsometricConvexMeasure620Part2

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

omit [IsAlgClosed K] in
private theorem convex_measure_exists_lem_544 (s : OnePoint K) : ∃ s', s ≠ s' := by
  by_cases h : s = OnePoint.infty
  · exact ⟨((0 : K) : OnePoint K), by rw [h]; exact (OnePoint.coe_ne_infty _).symm⟩
  · exact ⟨_, h⟩

section One
variable (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem convex_measure_prop_lem_340 (h : s ≠ s') (c : ℝ≥0) (x : CoreArithmeticNs2402 M) :
    ConvexMeasureNs1122 (c • coeffAbsSumDef M s) (c • coeffAbsSumDef M s') (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 x) :=
  ((combinatorics_graph_eq_lem_1168 hM h).convex_measure_iff_lem_44.1 (combinatorics_graph_prop_lem_590 hM s s' x)).abs_eq_lem_10 c

theorem convex_measure_ne_lem_2 (h : s ≠ s') (o : FilteredRingGrading.ConvexMeasureShiftNs (L s) (L s')) : FilteredRingGrading.ConvexMeasureShiftNs (convexMeasureDef_904 L c s) (convexMeasureDef_904 L c s') :=
  (convex_measure_eq_zero_lem_826 ((combinatorics_graph_eq_lem_1168 hM h).smul c) (convex_measure_eq_lem_2072 _ _ o) (convex_measure_prop_lem_340 hM h c _) (convex_measure_prop_lem_340 hM h c _)).1

theorem convex_measure_prop_lem_1288 (h : s ≠ s') (o : FilteredRingGrading.ConvexMeasureShiftNs (L s) (L s')) {y : CoreArithmeticNs2402 M} (k : FilteredRingGrading.WittSubspacePointsNs4 (L s) (L s') y) :
    FilteredRingGrading.WittSubspacePointsNs4 (convexMeasureDef_904 L c s) (convexMeasureDef_904 L c s') (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 y) := by
  refine (convex_measure_ne_lem_2 hM h o).convex_measure_iff_lem_44.2 ((convex_measure_eq_zero_lem_826 ((combinatorics_graph_eq_lem_1168 hM h).smul c) (convex_measure_eq_lem_2072 _ _ o)
    (convex_measure_prop_lem_340 hM h c _) (convex_measure_prop_lem_340 hM h c _)).2 _ (convex_measure_prop_lem_340 hM h c _) ?_)
  have e := o.convex_measure_iff_lem_44.1 k
  rwa [ConvexMeasureNs1122, convex_measure_eq_lem_7356, convex_measure_eq_lem_7356]

theorem convex_measure_eq_lem_232 (hc : c ≠ 0) (s : OnePoint K) : (convexMeasureDef_904 L c s).schemes_curves_eq_lem_2 = (L s).schemes_curves_eq_lem_2 ∗ IsSumExistsPred70 (c * (1 / 2)) := by
  have e : (coeffAbsSumDef M s).schemes_curves_eq_lem_2 = IsSumExistsPred70 (1 / 2) := convex_measure_eq_zero_lem_174 (L := (CombinatoricsGraphNs350 M).Sub Unit) (core_arithmetic_eq_lem_16452 hM) (core_arithmetic_eq_lem_7882 hM s)
  rw [convexMeasureDef_904, FilteredRingGrading.convex_measure_eq_zero_lem_898, FilteredRingGrading.convex_measure_le_lem_822, convex_measure_eq_lem_1608, convex_measure_eq_lem_5712 e hc]
  · rfl
  · intro a b
    exact core_arithmetic_eq_lem_15414 (abs_exists_lem_88 hM) ⟨_, rfl⟩ ⟨s, b / c, FilteredRingGrading.convex_measure_eq_lem_7182 hc _ _⟩

theorem convex_measure_eq_lem_6764 (s : OnePoint K) : dist (matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 (L s)) (convexMeasureDef_904 L c s) = c * (1 / 2) := by
  rw [convexMeasureDef_904, convex_measure_le_lem_3588, convex_measure_eq_lem_6884, coeffAbsSumDef, convex_measure_eq_lem_7006 (L := (CombinatoricsGraphNs350 M).Sub Unit) (core_arithmetic_eq_lem_16452 hM) (core_arithmetic_eq_lem_7882 hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem zmod_iff_lem_48 {L : OnePoint K → CoreArithmeticNs2402 M} {y : CoreArithmeticNs2402 M} : IsConvexMeasureEqPred28 L y ↔
    FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p (0 : ZMod p))) (L (linear_recurrence_le_lem p (1 : ZMod p))) y ∧
      FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p (0 : ZMod p))) (L (linear_recurrence_le_lem p .infty)) y ∧
        FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p (1 : ZMod p))) (L (linear_recurrence_le_lem p .infty)) y := by
  rw [zmod_eq_lem_362, zmod_eq_lem_840, core_arithmetic_eq_lem_6088]
  rfl

omit [CharP K p] [IsAlgClosed K] in
theorem convex_measure_prop_lem_826 {M' : ConvexMeasureNs826.{0} K} {L : OnePoint K → CoreArithmeticNs2402 M} {L' : OnePoint K → CoreArithmeticNs2402 M'} {y : CoreArithmeticNs2402 M} {y' : CoreArithmeticNs2402 M'}
    (h : ∀ s s', s ≠ s' → FilteredRingGrading.WittSubspacePointsNs4 (L (linear_recurrence_le_lem p s)) (L (linear_recurrence_le_lem p s')) y → FilteredRingGrading.WittSubspacePointsNs4 (L' (linear_recurrence_le_lem p s)) (L' (linear_recurrence_le_lem p s')) y')
    (k : IsConvexMeasureEqPred28 L y) : IsConvexMeasureEqPred28 L' y' := by
  rw [zmod_iff_lem_48 p] at k ⊢
  have matrix_linear_le_lem_662 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
  exact ⟨h _ _ matrix_linear_le_lem_662 k.1, h _ _ (OnePoint.coe_ne_infty _) k.2.1, h _ _ (OnePoint.coe_ne_infty _) k.2.2⟩

theorem convex_measure_prop_lem_978 (hM : M.mass_2 = 1) {L : OnePoint K → CoreArithmeticNs2402 M} (hL : ConvexMeasureNs512 p L) (i : ℕ) :
    ConvexMeasureNs512 p (convexMeasureDef_904 L ((p : ℝ≥0) ^ i)⁻¹) := by
  have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  refine ⟨fun s s' h => convex_measure_ne_lem_2 hM ((linear_recurrence_le_lem p).injective.ne h) (hL.matrix_linear_eq_lem_3368 s s' h), fun s => ?_⟩
  have hz : ∀ v ∈ convexMeasureDef_14 K, ∀ a, CoreArithmeticNs170.ConvexMeasureNs104 (Set.range ((zmodDef_404 M).app Unit)) Unit
      ((matrix_linear_prop_lem_2170 (zmodDef_404 M) matrix_linear_mem_lem_192 (L v)).step a) := fun v _ a => .gen ⟨_, rfl⟩
  have hz' : ∀ v ∈ convexMeasureDef_14 K, ∀ a,
      CoreArithmeticNs170.ConvexMeasureNs104 {U | ∃ s a, U = (coeffAbsSumDef M s).step a} Unit ((((p : ℝ≥0) ^ i)⁻¹ • coeffAbsSumDef M v).step a) :=
    fun v _ a => .gen ⟨v, _, FilteredRingGrading.convex_measure_eq_lem_7182 hc _ _⟩
  have e₁ : convexMeasureDef_844 p (convexMeasureDef_14 K) L (linear_recurrence_le_lem p s) = L (linear_recurrence_le_lem p s) := hL.injDef_56 s
  have e₂ : convexMeasureDef_844 p (convexMeasureDef_14 K) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • coeffAbsSumDef M v) (linear_recurrence_le_lem p s) =
      ((p : ℝ≥0) ^ i)⁻¹ • coeffAbsSumDef M (linear_recurrence_le_lem p s) :=
    (combinatorics_graph_eq_lem_330 p (combinatorics_graph_prop_lem_1196 p hM) i).injDef_56 s
  have e := convex_measure_eq_lem_1072 p (convexMeasureDef_14 K) _ _ (linear_recurrence_le_lem p s) (abs_exists_lem_88 hM) hz hz'
  rw [convex_measure_prop_lem_1358, e₁, e₂] at e
  exact e

omit [IsAlgClosed K] in
theorem convex_measure_prop_lem_886 {N P : ConvexMeasureNs826.{0} K} {φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170} (hφ : ∀ A, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A)
    {ψ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170} (hψ : ∀ A, matrixLinearDef_900 (M := P) (ψ.app Unit A) = matrixLinearDef_900 A) (A : M.Sub Unit) :
    matrixLinearDef_900 (M := P) ((ψ.comp φ).app Unit A) = matrixLinearDef_900 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem convex_measure_eq_lem_2868 {N P : ConvexMeasureNs826.{0} K} (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (hφ) (ψ : N.toCoreArithmeticNs170.Hom P.toCoreArithmeticNs170) (hψ) (x : CoreArithmeticNs2402 M) :
    matrix_linear_prop_lem_2170 (ψ.comp φ) (convex_measure_prop_lem_886 hφ hψ) x = matrix_linear_prop_lem_2170 ψ hψ (matrix_linear_prop_lem_2170 φ hφ x) := FilteredRingGrading.ext (funext fun _ => rfl)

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
  tail s A := ⟨(L s).convex_measure_le_lem_8 A, (FilteredRingGrading.convex_measure_prop_lem_1338 _ _).mono (add_zero _).ge, le_rfl⟩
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
    rw [convex_measure_eq_lem_2868 S.φ S.prop_fld_1122 (zmodDef_404 S.N) matrix_linear_mem_lem_192]
    exact convex_measure_prop_lem_1288 S.mass ((linear_recurrence_le_lem p).injective.ne ne) (S.matrix_linear_eq_lem_12798.matrix_linear_eq_lem_3368 s s' ne) (S.polynomial_rings_prop_lem_2038 s s' y ne k)
  dist_le s := by
    rw [convex_measure_eq_lem_2868 S.φ S.prop_fld_1122 (zmodDef_404 S.N) matrix_linear_mem_lem_192]
    refine (dist_triangle _ (matrix_linear_prop_lem_2170 (zmodDef_404 S.N) matrix_linear_mem_lem_192 (S.T s)) _).trans ?_
    rw [dist_comm, convex_measure_eq_lem_6764 S.mass, (convex_measure_eq_lem_3730 _ _).dist_eq]
    linarith [S.dist_le s]
  tail s A := by
    obtain ⟨y, hy, hd⟩ := S.tail s A
    obtain ⟨s', hs⟩ := convex_measure_exists_lem_544 s
    refine ⟨matrix_linear_prop_lem_2170 (zmodDef_404 S.N) matrix_linear_mem_lem_192 y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • coeffAbsSumDef S.N s,
      (ConvexMeasureNs78.box (ConvexMeasureNs78.convex_measure_prop_lem_10 _ _ _ hy) ((convex_measure_prop_lem_388 _).smul _)).mono (by linarith), ?_⟩
    rw [convexMeasureDef_904, ConvexMeasureNs1122.convex_measure_eq_lem_7224 ((combinatorics_graph_eq_lem_1168 S.mass hs).smul _) (convex_measure_prop_lem_340 S.mass hs _ _) (convex_measure_prop_lem_340 S.mass hs _ _),
      (convex_measure_eq_lem_3730 _ _).dist_eq]
    exact hd
  law s := by
    have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    rw [convex_measure_eq_lem_232 S.mass hc, S.law, Measure.conv_assoc]

variable (p) in
def IsConvexMeasureLtPred44 (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem convex_measure_lt_lem_124 (i₀ n : ℕ) : 0 < IsConvexMeasureLtPred44 p i₀ n :=
  NNReal.coe_pos.2 (inv_pos.2 (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))

theorem convex_measure_le_lem_1346 (i₀ n : ℕ) : 2 * IsConvexMeasureLtPred44 p i₀ (n + 1) ≤ IsConvexMeasureLtPred44 p i₀ n := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hx : (0 : ℝ) < (p : ℝ) ^ (i₀ + n) := pow_pos (by linarith) _
  simp only [IsConvexMeasureLtPred44, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← add_assoc, pow_succ, NNReal.coe_mul]
  rw [mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.2 hx.le)
    (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp)

theorem convex_measure_nonempty_lem_20 (hM : M.mass_2 = 1) (hL : ConvexMeasureNs512 p L) (i₀ n : ℕ) :
    Nonempty (MatrixLinearNs1402 p L (IsConvexMeasureLtPred44 p i₀ 0 - IsConvexMeasureLtPred44 p i₀ n) (IsAbsAbsEqPred6 (IsConvexMeasureLtPred44 p i₀) n)) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact ⟨MatrixLinearNs1402.mvpoly_poly_eq_lem_20 hM hL⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    have h := convex_measure_le_lem_1346 (p := p) i₀ n
    exact ⟨S.computable_eq_lem_30 (i₀ + n) (by simp only [IsConvexMeasureLtPred44] at h ⊢; linarith)⟩
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
