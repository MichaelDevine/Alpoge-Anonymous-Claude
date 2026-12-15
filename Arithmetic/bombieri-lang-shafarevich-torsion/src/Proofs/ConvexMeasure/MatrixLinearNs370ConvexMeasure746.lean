module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureCone
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4Part2
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEq
import Proofs.CombinatoricsGraph.MatrixLinearNs370AbsSumMem
import Proofs.CoreArithmetic.CoreArithmeticProdNsProdDetEq278
import Proofs.ConvexMeasure.CoreArithmeticProdNsIntegralEq20
import Proofs.MatrixLinear.CoreArithmeticProdNsSumMatrixLinearLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def convexMeasureDef_746 (Ξ x y : M.F) : ℝ := ⨅ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)
def MatrixLinearExpansionNs (Ξ x y : M.F) : Prop := convexMeasureDef_746 Ξ x y = 0
def convexMeasureDef_448 (x y : M.F) : Measure ℝ := (FilteredRingGrading.complex_analytic_eq_lem_698 x y).map fun q => q.1 - q.2

theorem convex_measure_eq_lem_4656 (V u u' : M.F) (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := ConvexMeasureNs826.tensor_liouville_eq_lem_138 h t
private theorem convex_measure_eq_lem_4034 {N : ConvexMeasureNs826.{0} K} {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {u u' : M.F}
    (e : dist (d.convexMeasureDef_370 u) (d.convexMeasureDef_370 u') = dist u u') : tensorLiouvilleDef_126 (d.convexMeasureDef_370 u) (d.convexMeasureDef_370 u') = tensorLiouvilleDef_126 u u' := by
  rw [tensorLiouvilleDef_126, tensorLiouvilleDef_126, e, d.convex_measure_eq_lem_6048, d.convex_measure_eq_lem_6048]
private theorem convex_measure_eq_lem_6776 {N : ConvexMeasureNs826.{0} K} {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F} (matrixLinearDef_1292 : ConvexMeasureNs826.TensorLiouvilleNs98 d V V')
    (u u' : M.F) (t : ℝ≥0) : tensorLiouvilleDef_126 (d.convexMeasureDef_370 u) (d.convexMeasureDef_370 (u' ⊞₂ t • V)) = tensorLiouvilleDef_126 (d.convexMeasureDef_370 u) (d.convexMeasureDef_370 u') + t * tensorLiouvilleDef_126 u V := by
  rw [matrixLinearDef_1292.tensor_liouville_eq_lem_366, matrixLinearDef_1292.matrix_linear_eq_lem_3368.core_arithmetic_eq_lem_10374 (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 u') (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 u), matrixLinearDef_1292.integral_eq_lem_164]
private theorem convex_measure_eq_lem_7652 (u V : M.F) (s : ℝ≥0) : tensorLiouvilleDef_126 (u ⊞₂ s • V) V = tensorLiouvilleDef_126 u V + s * norm_integral_eq_of_measurable_lem V ^ 2 := by
  obtain ⟨N, d, V', matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M V
  rw [← matrixLinearDef_1292.integral_eq_lem_164, convex_measure_eq_lem_500, convex_measure_eq_lem_6776 matrixLinearDef_1292, convex_measure_eq_lem_500, matrixLinearDef_1292.integral_eq_lem_164, convex_measure_eq_zero_lem_266]
private theorem convex_measure_eq_lem_7368 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (s t : ℝ≥0) :
    tensorLiouvilleDef_126 (u ⊞₂ s • V) (u' ⊞₂ t • V) = tensorLiouvilleDef_126 u u' + t * tensorLiouvilleDef_126 u V + s * tensorLiouvilleDef_126 u' V + s * t * norm_integral_eq_of_measurable_lem V ^ 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨N, d, V', matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M V
    refine (d.convex_measure_iff_lem_230 _ _).trans_eq ?_
    rw [convex_measure_eq_lem_6776 matrixLinearDef_1292, convex_measure_eq_lem_500, convex_measure_eq_lem_6776 matrixLinearDef_1292, convex_measure_eq_lem_500, convex_measure_eq_lem_4034 (matrixLinearDef_1292.convex_measure_eq_lem_4656 h), convex_measure_eq_lem_7652]
    ring
  · refine le_of_eq_of_le ?_ (CoreArithmeticProdNs.core_arithmetic_le_lem_5946 u (s • V) u' (t • V))
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_1146, convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 V u']
    ring
theorem convex_measure_eq_lem_2372 (V u u' : M.F) (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have sq : norm_integral_eq_of_measurable_lem ((u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V)) ^ 2 = norm_integral_eq_of_measurable_lem ((u ⊞₂ u') ⊞₂ (s + t) • V) ^ 2 := by
    simp only [convex_measure_le_lem_3988, convex_measure_eq_lem_7368 h, convex_measure_eq_lem_5064, convex_measure_eq_lem_6884, convex_measure_eq_lem_500 _ V, h, NNReal.coe_add]
    ring
  refine (convex_measure_eq_lem_7478 ((sq_eq_sq₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _)).1 sq).ge ?_).symm
  have h₁ := CoreArithmeticProdNs.core_arithmetic_le_lem_5946 (u ⊞₂ u') ((s + t) • V) u (s • V)
  have h₂ := CoreArithmeticProdNs.core_arithmetic_le_lem_5946 (u ⊞₂ u') ((s + t) • V) u' (t • V)
  have h₃ := convex_measure_le_lem_3684 u u u'
  have h₄ := convex_measure_le_lem_3684 u' u u'
  rw [convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 _ (_ ⊞₂ _)] at h₃ h₄
  rw [convex_measure_eq_lem_500 u' u] at h₄
  rw [sq]
  simp only [convex_measure_le_lem_3988, convex_measure_eq_lem_5064, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_6884, convex_measure_eq_lem_500 _ V, h, NNReal.coe_add] at h₁ h₂ ⊢
  linarith
theorem convex_measure_eq_lem_5168 (V u u' : M.F) (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') :
    convexMeasureDef_448 (u ⊞₂ V) (u' ⊞₂ V) = convexMeasureDef_448 u u' := by
  obtain ⟨N, d, V', matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M V
  have law : ∀ x y : M.F, dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = dist x y → FilteredRingGrading.complex_analytic_eq_lem_698 x y = FilteredRingGrading.complex_analytic_eq_lem_698 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) :=
    fun x y e => (FilteredRingGrading.convex_measure_eq_lem_1730 _ _ _ (convex_measure_eq_lem_4034 e).le).symm
  have box : ∀ x, d.convexMeasureDef_370 (x ⊞₂ V) = d.convexMeasureDef_370 x ⊞₂ d.convexMeasureDef_370 V := fun x => d.core_arithmetic_eq_lem_24402 (matrixLinearDef_1292.integral_eq_lem_164 x)
  have e : dist (d.convexMeasureDef_370 (u ⊞₂ V)) (d.convexMeasureDef_370 (u' ⊞₂ V)) = dist (u ⊞₂ V) (u' ⊞₂ V) := by
    rw [box, box, matrixLinearDef_1292.matrix_linear_eq_lem_3368.convex_measure_eq_lem_7224 (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 u) (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 u'), matrixLinearDef_1292.convex_measure_eq_lem_4656 h, ← convex_measure_eq_lem_4656 V u u' h 1, one_smul]
  rw [convexMeasureDef_448, convexMeasureDef_448, law _ _ e, law _ _ (matrixLinearDef_1292.convex_measure_eq_lem_4656 h), box, box]
  exact CoreArithmeticProdNs.convex_measure_eq_lem_4290 matrixLinearDef_1292.matrix_linear_eq_lem_3368 (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 u) (matrixLinearDef_1292.polynomial_rings_prop_lem_2038 u')
theorem convex_measure_eq_zero_lem_602 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  FilteredRingGrading.convex_measure_eq_lem_5132 x V s t
theorem convex_measure_eq_lem_2002 {𝒦 h_step_hyp_57072 : Set M.F} (h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦) (h_step_hyp_16438 : ConvexMeasureConeNs22 h_step_hyp_57072) (h : ∀ x ∈ 𝒦, ∀ y ∈ h_step_hyp_57072, tensorLiouvilleDef_126 x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨CoreArithmeticProdNs.core_arithmetic_eq_lem_4306 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy', CoreArithmeticProdNs.core_arithmetic_eq_lem_6496 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy', CoreArithmeticProdNs.core_arithmetic_eq_lem_22214 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy'⟩
private theorem convex_measure_eq_lem_3080 (x x' : M.F) (a c : ℝ≥0) :
    tensorLiouvilleDef_126 x' (a • x ⊞₂ c • x) = tensorLiouvilleDef_126 x' (a • x) + tensorLiouvilleDef_126 x' (c • x) := by
  simp only [convex_measure_mem_lem_142, convex_measure_eq_lem_5064, NNReal.coe_add, add_mul]
private theorem convex_measure_eq_lem_3896 (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [convex_measure_eq_lem_2372 x' _ _ (convex_measure_eq_lem_3080 x x' a c), convex_measure_mem_lem_142]
theorem abs_exists_lem_396 (x x' : M.F) : CoreArithmeticNs488 {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} where
  zero := ⟨0, 0, by simp⟩
  smul := by
    rintro c _ ⟨a, b, rfl⟩
    exact ⟨c * a, c * b, by rw [convex_measure_eq_lem_5054, mul_smul, mul_smul]⟩
  box := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩
    exact ⟨_, _, convex_measure_eq_lem_3896 x x' a b c d⟩
  add := by
    rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
    simp only [convex_measure_eq_lem_3896, convex_measure_eq_lem_7368 (convex_measure_eq_lem_3080 x x' _ _), convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, NNReal.coe_add]
    ring
theorem convex_measure_eq_zero_lem_844 {u x x' : M.F} (h : tensorLiouvilleDef_126 u x = 0) (h' : tensorLiouvilleDef_126 u x' = 0) (h'' : tensorLiouvilleDef_126 u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) :
    tensorLiouvilleDef_126 u (a • x ⊞₂ b • x') = 0 := by
  have nonneg : ∀ c d : ℝ≥0, 0 ≤ tensorLiouvilleDef_126 u (c • x ⊞₂ d • x') := fun c d => by
    simpa [convex_measure_eq_lem_5064, h, h'] using convex_measure_le_lem_3684 u (c • x) (d • x')
  have sum := convex_measure_le_lem_3684 u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [convex_measure_eq_lem_3896, add_comm b a, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_5064] at sum
  linarith [nonneg a b, nonneg b a, mul_nonpos_of_nonneg_of_nonpos (a + b).coe_nonneg h'']

theorem core_arithmetic_eq_lem_7428 {N : ConvexMeasureNs826.{0} K} {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {Ξ : M.F} {h_step_hyp_16826 : N.F} (h : ConvexMeasureNs826.TensorLiouvilleNs98 d Ξ h_step_hyp_16826) (x y : M.F) :
    convexMeasureDef_746 Ξ x y = dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) := (h.tensor_liouville_eq_lem_672 x y).symm
private theorem tendsto_le_lem_44 (Ξ x y : M.F) (t : ℝ≥0) : convexMeasureDef_746 Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ t
theorem tendsto_eq_lem_194 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (convexMeasureDef_746 Ξ x y)) :=
  tendsto_atTop_ciInf (convex_measure_eq_lem_4816 Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩
theorem convex_measure_le_lem_3508 (Ξ x y : M.F) : 0 ≤ convexMeasureDef_746 Ξ x y := le_ciInf fun _ => dist_nonneg
theorem convex_measure_le_lem_3152 (Ξ x y : M.F) : convexMeasureDef_746 Ξ x y ≤ dist x y := by simpa using tendsto_le_lem_44 Ξ x y 0
theorem convex_measure_le_lem_1056 (Ξ x y : M.F) : convexMeasureDef_746 Ξ x y = convexMeasureDef_746 Ξ y x := iInf_congr fun _ => dist_comm _ _
theorem convex_measure_le_lem_1928 (Ξ x y z : M.F) : convexMeasureDef_746 Ξ x z ≤ convexMeasureDef_746 Ξ x y + convexMeasureDef_746 Ξ y z := by
  obtain ⟨N, d, h_step_hyp_16826, matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  simp only [core_arithmetic_eq_lem_7428 matrixLinearDef_1292, dist_triangle]
theorem convex_measure_eq_lem_4244 (Ξ x y : M.F) (c : ℝ≥0) : convexMeasureDef_746 Ξ (c • x) (c • y) = c * convexMeasureDef_746 Ξ x y := by
  obtain ⟨N, d, h_step_hyp_16826, matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  simp only [core_arithmetic_eq_lem_7428 matrixLinearDef_1292, d.core_arithmetic_eq_lem_14476, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
theorem convex_measure_iff_lem_332 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : MatrixLinearExpansionNs Ξ x y :=
  le_antisymm ((tendsto_le_lem_44 Ξ x y t).trans_eq (dist_eq_zero.2 h)) (convex_measure_le_lem_3508 Ξ x y)
private theorem convex_measure_iff_lem_80 {N : ConvexMeasureNs826.{0} K} {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {Ξ : M.F} {h_step_hyp_16826 : N.F} (matrixLinearDef_1292 : ConvexMeasureNs826.TensorLiouvilleNs98 d Ξ h_step_hyp_16826)
    {x y : M.F} : MatrixLinearExpansionNs Ξ x y ↔ d.convexMeasureDef_370 x = d.convexMeasureDef_370 y := by rw [MatrixLinearExpansionNs, core_arithmetic_eq_lem_7428 matrixLinearDef_1292, dist_eq_zero]
theorem MatrixLinearExpansionNs.schemes_curves_eq_lem_2 {Ξ x y : M.F} (h : MatrixLinearExpansionNs Ξ x y) : x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 ∧ norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem y ∧ tensorLiouvilleDef_126 Ξ x = tensorLiouvilleDef_126 Ξ y := by
  obtain ⟨N, d, h_step_hyp_16826, matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  have e := (convex_measure_iff_lem_80 matrixLinearDef_1292).1 h
  refine ⟨?_, ?_, ?_⟩
  · rw [← d.convex_measure_eq_lem_4110, e, d.convex_measure_eq_lem_4110]
  · rw [← d.convex_measure_eq_lem_6048, e, d.convex_measure_eq_lem_6048]
  · rw [convex_measure_eq_lem_500, ← matrixLinearDef_1292.integral_eq_lem_164, e, matrixLinearDef_1292.integral_eq_lem_164, convex_measure_eq_lem_500]
theorem convex_measure_iff_lem_106 {x y : M.F} : MatrixLinearExpansionNs 0 x y ↔ x = y := by simp [MatrixLinearExpansionNs, convexMeasureDef_746]
section ArtinGaloisNs1492
variable {Ξ h_step_hyp_16826 : M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826)
include h_step_hyp_60028
theorem convex_measure_eq_lem_2972 {y y' : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (hy' : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y') : convexMeasureDef_746 Ξ y y' = dist y y' := by
  simp only [convexMeasureDef_746, (h_step_hyp_60028.smul _).convex_measure_eq_lem_7224 (h_step_hyp_60028.convex_measure_eq_lem_2440 hy _) (h_step_hyp_60028.convex_measure_eq_lem_2440 hy' _), ciInf_const]
private theorem convex_measure_eq_lem_7414 {N : ConvexMeasureNs826.{0} K} {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V' : N.F} (matrixLinearDef_1292 : ConvexMeasureNs826.TensorLiouvilleNs98 d Ξ V') {y y' : M.F}
    (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (hy' : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y') : tensorLiouvilleDef_126 (d.convexMeasureDef_370 y) (d.convexMeasureDef_370 y') = tensorLiouvilleDef_126 y y' :=
  convex_measure_eq_lem_4034 ((core_arithmetic_eq_lem_7428 matrixLinearDef_1292 y y').symm.trans (convex_measure_eq_lem_2972 h_step_hyp_60028 hy hy'))
theorem convex_measure_le_lem_2950 {x y u : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (hu : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 u) :
    tensorLiouvilleDef_126 x u ≤ tensorLiouvilleDef_126 y u + convexMeasureDef_746 Ξ x y * norm_integral_eq_of_measurable_lem u := by
  obtain ⟨N, d, V', matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  have IsSumZmodLePred8 := convex_measure_le_lem_66 (d.convexMeasureDef_370 u) (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y)
  rw [convex_measure_eq_lem_7414 h_step_hyp_60028 matrixLinearDef_1292 hu hy, d.convex_measure_eq_lem_6048, ← core_arithmetic_eq_lem_7428 matrixLinearDef_1292, convex_measure_eq_lem_500 u y] at IsSumZmodLePred8
  linarith [d.convex_measure_iff_lem_230 u x, convex_measure_eq_lem_500 u x]
theorem convex_measure_le_lem_3902 {x x' y y' : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (hy' : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y') (h : MatrixLinearExpansionNs Ξ x y) (h' : MatrixLinearExpansionNs Ξ x' y') :
    tensorLiouvilleDef_126 x x' ≤ tensorLiouvilleDef_126 y y' ∧ (tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x' → MatrixLinearExpansionNs Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V', matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  rw [convex_measure_iff_lem_80 matrixLinearDef_1292] at h h' ⊢
  have abs_le_lem_984 := convex_measure_eq_lem_7414 h_step_hyp_60028 matrixLinearDef_1292 hy hy'
  have e : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') = tensorLiouvilleDef_126 y y' := by rw [h, h', abs_le_lem_984]
  refine ⟨(d.convex_measure_iff_lem_230 x x').trans_eq e, fun le => ?_⟩
  rw [d.core_arithmetic_eq_lem_24402 (le_antisymm (e.trans_le le) (d.convex_measure_iff_lem_230 x x')), d.core_arithmetic_eq_lem_24402 abs_le_lem_984, h, h']
theorem convex_measure_le_lem_3434 {x y : ℕ → M.F} (hy : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (y i)) (h : ∀ i, MatrixLinearExpansionNs Ξ (x i) (y i)) (N : ℕ) :
    norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 x N) ^ 2 + convexMeasureDef_746 Ξ (IsPolynomialRingsExistsPred102 x N) (IsPolynomialRingsExistsPred102 y N) ^ 2 ≤ norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 y N) ^ 2 := by
  obtain ⟨N', d, V', matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  have e : ∀ i, d.convexMeasureDef_370 (x i) = d.convexMeasureDef_370 (y i) := fun i => (convex_measure_iff_lem_80 matrixLinearDef_1292).1 (h i)
  have map : d.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 y N) = IsPolynomialRingsExistsPred102 (fun i => d.convexMeasureDef_370 (y i)) N :=
    combinatorics_graph_eq_lem_2762 h_step_hyp_60028.abs_eq_lem_1020 (fun u hu u' hu' => (core_arithmetic_eq_lem_7428 matrixLinearDef_1292 u u').symm.trans (convex_measure_eq_lem_2972 h_step_hyp_60028 hu hu')) hy N
  have pos : (0 : ℝ) < N + 1 := by positivity
  have var := sum_le_lem_1230 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.convexMeasureDef_370 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 x N))
  have IsSumZmodLePred8 : ∑ i ∈ Finset.range (N + 1), dist (d.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 x N)) (d.convexMeasureDef_370 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (IsPolynomialRingsExistsPred102 x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← core_arithmetic_eq_lem_7428 matrixLinearDef_1292]
    exact pow_le_pow_left₀ (convex_measure_le_lem_3508 _ _ _) (convex_measure_le_lem_3152 _ _ _) 2
  have hx := (convex_measure_le_of_sum_lem_12 x N).2.1
  have hy' := (convex_measure_le_of_sum_lem_12 (fun i => d.convexMeasureDef_370 (y i)) N).2.1
  simp only [← e, d.convex_measure_eq_lem_6048] at hy'
  simp only [e] at hy'
  rw [← IsPolynomialRingsExistsPred102, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, hy', ← map, ← core_arithmetic_eq_lem_7428 matrixLinearDef_1292,
    d.convex_measure_eq_lem_6048] at var
  linarith [div_le_div_of_nonneg_right IsSumZmodLePred8 pos.le]
end ArtinGaloisNs1492
theorem convex_measure_prop_lem_1298 {Ξ V V₁ V₂ x x' : M.F} (h : MatrixLinearExpansionNs Ξ x x') (o₁ : FilteredRingGrading.ConvexMeasureShiftNs V V₁) (o₂ : FilteredRingGrading.ConvexMeasureShiftNs V V₂)
    (k₁ : FilteredRingGrading.WittSubspacePointsNs4 V V₁ x) (k₁' : FilteredRingGrading.WittSubspacePointsNs4 V V₁ Ξ) (k₂ : FilteredRingGrading.WittSubspacePointsNs4 V V₂ x') (k₂' : FilteredRingGrading.WittSubspacePointsNs4 V V₂ Ξ) :
    MatrixLinearExpansionNs (Ξ ⊞₂ V) x x' := by
  refine le_antisymm (le_of_le_of_eq (le_ciInf fun t => (tendsto_le_lem_44 _ x x' t).trans ?_) h) (convex_measure_le_lem_3508 _ _ _)
  rw [convex_measure_eq_lem_5054, ← (o₁.smul t).convex_measure_eq_lem_1594 (o₁.convex_measure_eq_lem_2440 k₁ t) (o₁.convex_measure_eq_lem_2440 (o₁.convex_measure_eq_lem_3316 k₁' t) t),
    ← (o₂.smul t).convex_measure_eq_lem_1594 (o₂.convex_measure_eq_lem_2440 k₂ t) (o₂.convex_measure_eq_lem_2440 (o₂.convex_measure_eq_lem_3316 k₂' t) t)]
  simpa using convex_measure_eq_lem_7224 (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem convex_measure_prop_of_matrix_lem_34 {a b b' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (h' : FilteredRingGrading.ConvexMeasureShiftNs a b') {ρ κ κ' : Type} [Fintype ρ] [Fintype κ]
    [Fintype κ'] (x : κ → M.F) (y : κ' → M.F) (hx : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (x i))
    (hy : ∀ k, FilteredRingGrading.WittSubspacePointsNs4 a b (y k) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, CoreArithmeticNs170.Sub.suppSumDef (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, CoreArithmeticNs170.Sub.suppSumDef (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  CoreArithmeticProdNs.convex_measure_prop_of_matrix_lem_34 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end PlacedTensorLiouville.MatrixLinearNs370
