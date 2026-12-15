module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure4Part3
import Proofs.CoreArithmetic.ConvexMeasureShiftNsWittSubspaceEqPart2
import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem
import Proofs.CoreArithmetic.CoreArithmeticProdNsProdCoreArithmeticEq
import Proofs.ConvexMeasure.CoreArithmeticProdNsIntegralEq20Part2
import Proofs.MatrixLinear.CoreArithmeticProdNsSumMatrixLinearLePart2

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

private lemma abs_eq_lem_472 (V x : M.F) (s : ℝ≥0) : tensorLiouvilleDef_126 V (x ⊞₂ s • V) = tensorLiouvilleDef_126 V x + s * norm_integral_eq_of_measurable_lem V ^ 2 := by
  have e := congrArg (fun z => norm_integral_eq_of_measurable_lem z ^ 2) (FilteredRingGrading.convex_measure_eq_lem_5132 x V s 1)
  simp only [convex_measure_le_lem_3988, convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, mul_pow] at e
  push_cast at e
  nlinarith [convex_measure_eq_lem_500 V x, convex_measure_eq_lem_500 V (x ⊞₂ s • V)]

private lemma convex_measure_eq_lem_2272 (x x' : M.F) (a c : ℝ≥0) :
    tensorLiouvilleDef_126 x' (a • x ⊞₂ c • x) = tensorLiouvilleDef_126 x' (a • x) + tensorLiouvilleDef_126 x' (c • x) := by
  rw [convex_measure_mem_lem_142, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064]; push_cast; ring

private lemma convex_measure_eq_lem_3194 {Ξ h_step_hyp_16826 : M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826) {N : ConvexMeasureNs826.{0} K} {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N}
    {V : N.F} (matrixLinearDef_1292 : ConvexMeasureNs826.TensorLiouvilleNs98 d Ξ V) {y y' : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y)
    (hy' : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y') :
    dist (d.convexMeasureDef_370 y) (d.convexMeasureDef_370 y') = dist y y' ∧ tensorLiouvilleDef_126 (d.convexMeasureDef_370 y) (d.convexMeasureDef_370 y') = tensorLiouvilleDef_126 y y' := by
  have hr := matrixLinearDef_1292.convex_measure_eq_lem_4656 (h_step_hyp_60028.convex_measure_eq_lem_5946 hy hy')
  refine ⟨hr, ?_⟩
  have h1 := abs_le_lem_16 (d.convexMeasureDef_370 y) (d.convexMeasureDef_370 y')
  have h2 := abs_le_lem_16 y y'
  rw [d.convex_measure_eq_lem_6048, d.convex_measure_eq_lem_6048, hr] at h1
  linarith

private lemma convex_measure_eq_lem_3230 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (t : ℝ≥0) :
    tensorLiouvilleDef_126 u (u' ⊞₂ t • V) = tensorLiouvilleDef_126 u u' + t * tensorLiouvilleDef_126 u V := by
  have ht : tensorLiouvilleDef_126 (t • V) (u ⊞₂ u') = tensorLiouvilleDef_126 (t • V) u + tensorLiouvilleDef_126 (t • V) u' := by simp [convex_measure_eq_lem_1146, h]; ring
  have hd := CoreArithmeticProdNs.core_arithmetic_le_lem_332
    (by rw [CoreArithmeticProdNs.core_arithmetic_eq_lem_9892 ht]; exact convex_measure_le_lem_3588 _ _)
    (by rw [dist_comm]; exact convex_measure_le_lem_3588 u' (t • V)) (convex_measure_le_lem_3588 u (t • V))
  rw [abs_le_lem_16 u u', abs_le_lem_16 u (u' ⊞₂ t • V), abs_le_lem_16 u' (u ⊞₂ t • V),
    convex_measure_le_lem_3988, convex_measure_le_lem_3988] at hd
  linarith [convex_measure_le_lem_3684 u u' (t • V), convex_measure_le_lem_3684 u' u (t • V), convex_measure_eq_lem_500 u' u, convex_measure_eq_lem_5064 t u V]

private lemma convex_measure_eq_lem_4170 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (t : ℝ≥0) :
    (u ⊞₂ u') ⊞₂ t • V = u ⊞₂ (u' ⊞₂ t • V) := by
  have e : tensorLiouvilleDef_126 u (u' ⊞₂ t • V) = tensorLiouvilleDef_126 u u' + tensorLiouvilleDef_126 u (t • V) := by
    rw [convex_measure_eq_lem_3230 h t, convex_measure_eq_lem_5064]
  have hT : tensorLiouvilleDef_126 (u ⊞₂ u') (t • V) = tensorLiouvilleDef_126 u (t • V) + tensorLiouvilleDef_126 u' (t • V) := by
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ V, h, convex_measure_eq_lem_500 V u, convex_measure_eq_lem_500 V u']
    ring
  have n1 := convex_measure_le_lem_3988 (u ⊞₂ u') (t • V)
  have polynomial_rings_not_lem_24 := convex_measure_le_lem_3988 u (u' ⊞₂ t • V)
  have hw : norm_integral_eq_of_measurable_lem ((u ⊞₂ u') ⊞₂ t • V) ^ 2 = norm_integral_eq_of_measurable_lem (u ⊞₂ (u' ⊞₂ t • V)) ^ 2 := by
    linarith [convex_measure_le_lem_3988 u u', convex_measure_le_lem_3988 u' (t • V)]
  refine convex_measure_eq_lem_7478 ((sq_eq_sq₀ dist_nonneg dist_nonneg).1 hw).le ?_
  linarith [convex_measure_le_lem_3684 u (u ⊞₂ u') (t • V), convex_measure_le_lem_3684 u u u', convex_measure_le_lem_3684 (u' ⊞₂ t • V) (u ⊞₂ u') (t • V),
    convex_measure_le_lem_3684 (u' ⊞₂ t • V) u u', convex_measure_le_lem_3684 u' u' (t • V), convex_measure_le_lem_3684 (t • V) u' (t • V), convex_measure_eq_zero_lem_266 u,
    convex_measure_eq_lem_500 ((u ⊞₂ u') ⊞₂ t • V) u, convex_measure_eq_lem_500 ((u ⊞₂ u') ⊞₂ t • V) (u' ⊞₂ t • V),
    convex_measure_eq_lem_500 (u' ⊞₂ t • V) u, convex_measure_eq_lem_500 (u' ⊞₂ t • V) u', convex_measure_eq_lem_500 (u' ⊞₂ t • V) (t • V),
    convex_measure_eq_lem_500 (t • V) u', convex_measure_eq_zero_lem_266 u', convex_measure_eq_zero_lem_266 (t • V), convex_measure_le_lem_3988 u u', convex_measure_le_lem_3988 u' (t • V)]

private lemma convex_measure_eq_lem_960 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (t : ℝ≥0) :
    tensorLiouvilleDef_126 V (u ⊞₂ (u' ⊞₂ t • V)) = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V (u' ⊞₂ t • V) := by
  rw [← convex_measure_eq_lem_4170 h t, abs_eq_lem_472, abs_eq_lem_472, h]; ring

private lemma convex_measure_eq_lem_5556 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := by
  have h' : tensorLiouvilleDef_126 V (u' ⊞₂ u) = tensorLiouvilleDef_126 V u' + tensorLiouvilleDef_126 V u := by rw [convex_measure_eq_lem_5090, h, add_comm]
  have h'' : tensorLiouvilleDef_126 V ((u ⊞₂ s • V) ⊞₂ u') = tensorLiouvilleDef_126 V (u ⊞₂ s • V) + tensorLiouvilleDef_126 V u' := by
    rw [convex_measure_eq_lem_5090, add_comm]; exact convex_measure_eq_lem_960 h' s
  rw [← convex_measure_eq_lem_4170 h'' t, convex_measure_eq_lem_5090 (u ⊞₂ s • V) u', ← convex_measure_eq_lem_4170 h' s,
    convex_measure_eq_lem_5090 u' u, FilteredRingGrading.convex_measure_eq_lem_5132]

private lemma convex_measure_eq_lem_5688 {V u u' : M.F} (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (s t : ℝ≥0) :
    tensorLiouvilleDef_126 (u ⊞₂ s • V) (u' ⊞₂ t • V) = tensorLiouvilleDef_126 u u' + t * tensorLiouvilleDef_126 u V + s * tensorLiouvilleDef_126 u' V + s * t * norm_integral_eq_of_measurable_lem V ^ 2 := by
  have hy : tensorLiouvilleDef_126 V ((u' ⊞₂ t • V) ⊞₂ u) = tensorLiouvilleDef_126 V (u' ⊞₂ t • V) + tensorLiouvilleDef_126 V u := by
    rw [convex_measure_eq_lem_5090, add_comm, convex_measure_eq_lem_960 h]
  rw [convex_measure_eq_lem_500, convex_measure_eq_lem_3230 hy s, convex_measure_eq_lem_500 _ u, convex_measure_eq_lem_3230 h t,
    convex_measure_eq_lem_500 (u' ⊞₂ t • V) V, abs_eq_lem_472 V u' t, convex_measure_eq_lem_500 V u']
  ring

private lemma core_arithmetic_eq_lem_22256 (x x' : M.F) (a b c d : ℝ≥0) :
    (a • x ⊞₂ b • x') ⊞₂ (c • x ⊞₂ d • x') = (a + c) • x ⊞₂ (b + d) • x' := by
  rw [convex_measure_eq_lem_5556 (convex_measure_eq_lem_2272 x x' a c), convex_measure_mem_lem_142]

private lemma artin_galois_le_lem_196 (x x' : M.F) (a b c d : ℝ≥0) : tensorLiouvilleDef_126 (a • x ⊞₂ b • x') (c • x ⊞₂ d • x') =
    a * c * norm_integral_eq_of_measurable_lem x ^ 2 + (a * d + b * c) * tensorLiouvilleDef_126 x x' + b * d * norm_integral_eq_of_measurable_lem x' ^ 2 := by
  rw [convex_measure_eq_lem_5688 (convex_measure_eq_lem_2272 x x' a c), convex_measure_le_lem_1476, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_zero_lem_266]; ring

theorem convex_measure_eq_lem_4656 (V u u' : M.F) (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (t : ℝ≥0) :
    dist (u ⊞₂ t • V) (u' ⊞₂ t • V) = dist u u' := ConvexMeasureNs826.tensor_liouville_eq_lem_138 h t

theorem convex_measure_eq_lem_2372 (V u u' : M.F) (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') (s t : ℝ≥0) :
    (u ⊞₂ s • V) ⊞₂ (u' ⊞₂ t • V) = (u ⊞₂ u') ⊞₂ (s + t) • V := convex_measure_eq_lem_5556 h s t

theorem convex_measure_eq_lem_5168 (V u u' : M.F) (h : tensorLiouvilleDef_126 V (u ⊞₂ u') = tensorLiouvilleDef_126 V u + tensorLiouvilleDef_126 V u') :
    convexMeasureDef_448 (u ⊞₂ V) (u' ⊞₂ V) = convexMeasureDef_448 u u' := by
  obtain ⟨N, d, V', hg⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M V
  have key {x y : M.F} (e : tensorLiouvilleDef_126 V (x ⊞₂ y) = tensorLiouvilleDef_126 V x + tensorLiouvilleDef_126 V y) :
      FilteredRingGrading.complex_analytic_eq_lem_698 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = FilteredRingGrading.complex_analytic_eq_lem_698 x y := by
    refine FilteredRingGrading.convex_measure_eq_lem_1730 _ _ _ (le_of_eq ?_)
    change tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = tensorLiouvilleDef_126 x y
    simp only [tensorLiouvilleDef_126, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_6048, hg.convex_measure_eq_lem_4656 e]
  have e2 : tensorLiouvilleDef_126 V ((u ⊞₂ (1 : ℝ≥0) • V) ⊞₂ (u' ⊞₂ (1 : ℝ≥0) • V)) =
      tensorLiouvilleDef_126 V (u ⊞₂ (1 : ℝ≥0) • V) + tensorLiouvilleDef_126 V (u' ⊞₂ (1 : ℝ≥0) • V) := by
    rw [convex_measure_eq_lem_5556 h, abs_eq_lem_472, abs_eq_lem_472,
      abs_eq_lem_472, h]; push_cast; ring
  unfold convexMeasureDef_448
  rw [← one_smul ℝ≥0 V, ← key e2, hg.tensor_liouville_eq_lem_366, hg.tensor_liouville_eq_lem_366, one_smul,
    CoreArithmeticProdNs.convex_measure_eq_lem_4290 hg.matrix_linear_eq_lem_3368 (hg.polynomial_rings_prop_lem_2038 u) (hg.polynomial_rings_prop_lem_2038 u'), key h]

theorem convex_measure_eq_zero_lem_602 (x V : M.F) (s t : ℝ≥0) : (x ⊞₂ s • V) ⊞₂ t • V = x ⊞₂ (s + t) • V :=
  FilteredRingGrading.convex_measure_eq_lem_5132 x V s t

theorem convex_measure_eq_lem_2002 {𝒦 h_step_hyp_57072 : Set M.F} (h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦) (h_step_hyp_16438 : ConvexMeasureConeNs22 h_step_hyp_57072)
    (h : ∀ x ∈ 𝒦, ∀ y ∈ h_step_hyp_57072, tensorLiouvilleDef_126 x y = 0)
    {x x' y y'} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ h_step_hyp_57072) (hy' : y' ∈ h_step_hyp_57072) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 ∧
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  ⟨CoreArithmeticProdNs.core_arithmetic_eq_lem_4306 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy', CoreArithmeticProdNs.core_arithmetic_eq_lem_6496 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy',
    CoreArithmeticProdNs.core_arithmetic_eq_lem_22214 h_step_hyp_13302 h_step_hyp_16438 h hx hx' hy hy'⟩

theorem abs_exists_lem_396 (x x' : M.F) : CoreArithmeticNs488 {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x'} := by
  refine ⟨⟨0, 0, by simp [convex_measure_eq_lem_2852]⟩,
    fun c _ ⟨a, b, h⟩ => ⟨c * a, c * b, by rw [h, convex_measure_eq_lem_5054, mul_smul, mul_smul]⟩,
    fun _ ⟨a, b, h⟩ _ ⟨c, d, h'⟩ => ⟨a + c, b + d, by rw [h, h', core_arithmetic_eq_lem_22256]⟩, ?_⟩
  rintro _ ⟨a, b, rfl⟩ _ ⟨c, d, rfl⟩ _ ⟨e, f, rfl⟩
  rw [core_arithmetic_eq_lem_22256, artin_galois_le_lem_196, artin_galois_le_lem_196, artin_galois_le_lem_196]; push_cast; ring

theorem convex_measure_eq_zero_lem_844 {u x x' : M.F} (h : tensorLiouvilleDef_126 u x = 0) (h' : tensorLiouvilleDef_126 u x' = 0)
    (h'' : tensorLiouvilleDef_126 u (x ⊞₂ x') ≤ 0) (a b : ℝ≥0) : tensorLiouvilleDef_126 u (a • x ⊞₂ b • x') = 0 := by
  have lo (c d : ℝ≥0) : 0 ≤ tensorLiouvilleDef_126 u (c • x ⊞₂ d • x') :=
    (by simp [convex_measure_eq_lem_5064, h, h'] : (0 : ℝ) = _).trans_le (convex_measure_le_lem_3684 u _ _)
  have e := core_arithmetic_eq_lem_22256 x x' a b b a
  rw [add_comm b a, ← convex_measure_eq_lem_5054] at e
  have up := convex_measure_le_lem_3684 u (a • x ⊞₂ b • x') (b • x ⊞₂ a • x')
  rw [e, convex_measure_eq_lem_5064] at up
  nlinarith [lo a b, lo b a, (a + b).coe_nonneg]

theorem core_arithmetic_eq_lem_7428 {N : ConvexMeasureNs826.{0} K} {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {Ξ : M.F} {h_step_hyp_16826 : N.F}
    (h : ConvexMeasureNs826.TensorLiouvilleNs98 d Ξ h_step_hyp_16826) (x y : M.F) : convexMeasureDef_746 Ξ x y = dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) := by
  rw [h.tensor_liouville_eq_lem_672]; rfl

private theorem convex_measure_le_lem_3908 (Ξ x y : M.F) (t : ℝ≥0) :
    convexMeasureDef_746 Ξ x y ≤ dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) :=
  ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact dist_nonneg⟩ t

theorem tendsto_eq_lem_194 (Ξ x y : M.F) :
    Tendsto (fun t : ℝ≥0 => dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ)) atTop (𝓝 (convexMeasureDef_746 Ξ x y)) :=
  tendsto_atTop_ciInf (convex_measure_eq_lem_4816 Ξ x y) ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩

theorem convex_measure_le_lem_3508 (Ξ x y : M.F) : 0 ≤ convexMeasureDef_746 Ξ x y := Real.iInf_nonneg fun _ => dist_nonneg

theorem convex_measure_le_lem_3152 (Ξ x y : M.F) : convexMeasureDef_746 Ξ x y ≤ dist x y := by
  simpa [CoreArithmeticNs3666.zero_smul', CoreArithmeticNs3666.convex_measure_eq_lem_2852] using convex_measure_le_lem_3908 Ξ x y 0

theorem convex_measure_le_lem_1056 (Ξ x y : M.F) : convexMeasureDef_746 Ξ x y = convexMeasureDef_746 Ξ y x := by simp only [convexMeasureDef_746, dist_comm]

theorem convex_measure_le_lem_1928 (Ξ x y z : M.F) : convexMeasureDef_746 Ξ x z ≤ convexMeasureDef_746 Ξ x y + convexMeasureDef_746 Ξ y z := by
  obtain ⟨_, _, _, g⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  simpa only [core_arithmetic_eq_lem_7428 g] using dist_triangle _ _ _

theorem convex_measure_eq_lem_4244 (Ξ x y : M.F) (c : ℝ≥0) : convexMeasureDef_746 Ξ (c • x) (c • y) = c * convexMeasureDef_746 Ξ x y := by
  obtain ⟨_, d, _, g⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  simp only [core_arithmetic_eq_lem_7428 g, d.core_arithmetic_eq_lem_14476, CoreArithmeticNs3666.tensor_liouville_eq_lem_858]

theorem convex_measure_iff_lem_332 {Ξ x y : M.F} {t : ℝ≥0} (h : x ⊞₂ t • Ξ = y ⊞₂ t • Ξ) : MatrixLinearExpansionNs Ξ x y :=
  le_antisymm (by simpa [h] using convex_measure_le_lem_3908 Ξ x y t) (convex_measure_le_lem_3508 Ξ x y)

theorem MatrixLinearExpansionNs.schemes_curves_eq_lem_2 {Ξ x y : M.F} (h : MatrixLinearExpansionNs Ξ x y) :
    x.schemes_curves_eq_lem_2 = y.schemes_curves_eq_lem_2 ∧ norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem y ∧ tensorLiouvilleDef_126 Ξ x = tensorLiouvilleDef_126 Ξ y := by
  obtain ⟨N, d, h_step_hyp_16826, hg⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  have h_eq_hyp_1016 : d.convexMeasureDef_370 x = d.convexMeasureDef_370 y := dist_eq_zero.mp ((core_arithmetic_eq_lem_7428 hg x y).symm.trans h)
  refine ⟨by rw [← d.convex_measure_eq_lem_4110 x, ← d.convex_measure_eq_lem_4110 y, h_eq_hyp_1016],
    by rw [← d.convex_measure_eq_lem_6048 x, ← d.convex_measure_eq_lem_6048 y, h_eq_hyp_1016], ?_⟩
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_500, ← hg.integral_eq_lem_164 x, h_eq_hyp_1016, hg.integral_eq_lem_164 y, CoreArithmeticNs3666.convex_measure_eq_lem_500]

theorem convex_measure_iff_lem_106 {x y : M.F} : MatrixLinearExpansionNs 0 x y ↔ x = y := by
  simp only [MatrixLinearExpansionNs, convexMeasureDef_746, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, CoreArithmeticNs3666.convex_measure_eq_lem_2852, ciInf_const, dist_eq_zero]

section ArtinGaloisNs1492

variable {Ξ h_step_hyp_16826 : M.F} (h_step_hyp_60028 : FilteredRingGrading.ConvexMeasureShiftNs Ξ h_step_hyp_16826)

include h_step_hyp_60028

theorem convex_measure_eq_lem_2972 {y y' : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (hy' : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y') :
    convexMeasureDef_746 Ξ y y' = dist y y' := by
  obtain ⟨N, d, V, matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  exact (core_arithmetic_eq_lem_7428 matrixLinearDef_1292 y y').trans (convex_measure_eq_lem_3194 h_step_hyp_60028 matrixLinearDef_1292 hy hy').1

theorem convex_measure_le_lem_2950 {x y u : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (hu : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 u) :
    tensorLiouvilleDef_126 x u ≤ tensorLiouvilleDef_126 y u + convexMeasureDef_746 Ξ x y * norm_integral_eq_of_measurable_lem u := by
  obtain ⟨N, d, V, matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  have h := convex_measure_le_lem_66 (d.convexMeasureDef_370 u) (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y)
  rw [convex_measure_eq_lem_500 (d.convexMeasureDef_370 u), convex_measure_eq_lem_500 (d.convexMeasureDef_370 u), d.convex_measure_eq_lem_6048, ← core_arithmetic_eq_lem_7428 matrixLinearDef_1292,
    (convex_measure_eq_lem_3194 h_step_hyp_60028 matrixLinearDef_1292 hy hu).2] at h
  nlinarith [d.convex_measure_iff_lem_230 x u]

theorem convex_measure_le_lem_3902 {x x' y y' : M.F} (hy : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y) (hy' : FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 y')
    (h : MatrixLinearExpansionNs Ξ x y) (h' : MatrixLinearExpansionNs Ξ x' y') :
    tensorLiouvilleDef_126 x x' ≤ tensorLiouvilleDef_126 y y' ∧ (tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x' → MatrixLinearExpansionNs Ξ (x ⊞₂ x') (y ⊞₂ y')) := by
  obtain ⟨N, d, V, matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  have ex := dist_eq_zero.1 ((core_arithmetic_eq_lem_7428 matrixLinearDef_1292 x y).symm.trans h)
  have ex' := dist_eq_zero.1 ((core_arithmetic_eq_lem_7428 matrixLinearDef_1292 x' y').symm.trans h')
  have hk := (convex_measure_eq_lem_3194 h_step_hyp_60028 matrixLinearDef_1292 hy hy').2
  have hp : tensorLiouvilleDef_126 x x' ≤ tensorLiouvilleDef_126 y y' := by simpa [ex, ex', hk] using d.convex_measure_iff_lem_230 x x'
  refine ⟨hp, fun IsSumExistsPred28 => (core_arithmetic_eq_lem_7428 matrixLinearDef_1292 _ _).trans ?_⟩
  rw [d.core_arithmetic_eq_lem_24402 (by rw [ex, ex', hk]; exact le_antisymm IsSumExistsPred28 hp), d.core_arithmetic_eq_lem_24402 hk, ex, ex', dist_self]

theorem convex_measure_le_lem_3434 {x y : ℕ → M.F} (hy : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 Ξ h_step_hyp_16826 (y i))
    (h : ∀ i, MatrixLinearExpansionNs Ξ (x i) (y i)) (N : ℕ) :
    norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 x N) ^ 2 + convexMeasureDef_746 Ξ (IsPolynomialRingsExistsPred102 x N) (IsPolynomialRingsExistsPred102 y N) ^ 2 ≤ norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 y N) ^ 2 := by
  obtain ⟨N', d, V', matrixLinearDef_1292⟩ := ConvexMeasureNs826.tensor_liouville_exists_lem_64 M Ξ
  have e i : d.convexMeasureDef_370 (x i) = d.convexMeasureDef_370 (y i) := dist_eq_zero.1 ((core_arithmetic_eq_lem_7428 matrixLinearDef_1292 _ _).symm.trans (h i))
  have hm : d.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 y N) = IsPolynomialRingsExistsPred102 (fun i => d.convexMeasureDef_370 (y i)) N :=
    combinatorics_graph_eq_lem_2762 h_step_hyp_60028.abs_eq_lem_1020
      (fun u hu u' hu' => (core_arithmetic_eq_lem_7428 matrixLinearDef_1292 u u').symm.trans (convex_measure_eq_lem_2972 h_step_hyp_60028 hu hu')) hy N
  have hN : (0 : ℝ) < N + 1 := by positivity
  have sp := sum_le_lem_1230 (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (fun i => d.convexMeasureDef_370 (y i))
    (fun _ _ => by positivity) (by simp; field_simp) (d.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 x N))
  have le : ∑ i ∈ Finset.range (N + 1), dist (d.convexMeasureDef_370 (IsPolynomialRingsExistsPred102 x N)) (d.convexMeasureDef_370 (y i)) ^ 2 ≤
      ∑ i ∈ Finset.range (N + 1), dist (IsPolynomialRingsExistsPred102 x N) (x i) ^ 2 := Finset.sum_le_sum fun i _ => by
    rw [← e i, ← core_arithmetic_eq_lem_7428 matrixLinearDef_1292]
    exact pow_le_pow_left₀ (convex_measure_le_lem_3508 _ _ _) (convex_measure_le_lem_3152 _ _ _) 2
  have matrixLinearDef_1608 := (convex_measure_le_of_sum_lem_12 x N).2.1
  have IsMatrixSumEqPred2 := (convex_measure_le_of_sum_lem_12 (fun i => d.convexMeasureDef_370 (y i)) N).2.1
  simp only [← e, d.convex_measure_eq_lem_6048] at IsMatrixSumEqPred2
  simp only [e] at IsMatrixSumEqPred2
  rw [← IsPolynomialRingsExistsPred102, ← Finset.mul_sum, ← Finset.mul_sum, one_div_mul_eq_div, one_div_mul_eq_div, IsMatrixSumEqPred2, ← hm,
    ← core_arithmetic_eq_lem_7428 matrixLinearDef_1292, d.convex_measure_eq_lem_6048] at sp
  linarith [div_le_div_of_nonneg_right le hN.le]

end ArtinGaloisNs1492

theorem convex_measure_prop_lem_1298 {Ξ V V₁ V₂ x x' : M.F} (h : MatrixLinearExpansionNs Ξ x x') (o₁ : FilteredRingGrading.ConvexMeasureShiftNs V V₁)
    (o₂ : FilteredRingGrading.ConvexMeasureShiftNs V V₂) (k₁ : FilteredRingGrading.WittSubspacePointsNs4 V V₁ x) (k₁' : FilteredRingGrading.WittSubspacePointsNs4 V V₁ Ξ) (k₂ : FilteredRingGrading.WittSubspacePointsNs4 V V₂ x')
    (k₂' : FilteredRingGrading.WittSubspacePointsNs4 V V₂ Ξ) : MatrixLinearExpansionNs (Ξ ⊞₂ V) x x' := by
  have e : ∀ {W z}, FilteredRingGrading.ConvexMeasureShiftNs V W → FilteredRingGrading.WittSubspacePointsNs4 V W z → FilteredRingGrading.WittSubspacePointsNs4 V W Ξ → ∀ t : ℝ≥0,
      z ⊞₂ t • (Ξ ⊞₂ V) = (z ⊞₂ t • Ξ) ⊞₂ t • V := fun o hz h_step_hyp_60028 t => by
    rw [convex_measure_eq_lem_5054]
    exact ((o.smul t).convex_measure_eq_lem_1594 (o.convex_measure_eq_lem_2440 hz t) (o.convex_measure_eq_lem_2440 (o.convex_measure_eq_lem_3316 h_step_hyp_60028 t) t)).symm
  refine le_antisymm ((ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ fun t => ?_).trans_eq
    (h : convexMeasureDef_746 Ξ x x' = 0)) (convex_measure_le_lem_3508 _ _ _)
  simpa [e o₁ k₁ k₁', e o₂ k₂ k₂'] using convex_measure_eq_lem_7224 (x ⊞₂ t • Ξ) (t • V) (x' ⊞₂ t • Ξ) (t • V)

theorem convex_measure_prop_of_matrix_lem_34 {a b b' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs a b) (h' : FilteredRingGrading.ConvexMeasureShiftNs a b') {ρ κ κ' : Type}
    [Fintype ρ] [Fintype κ] [Fintype κ'] (x : κ → M.F) (y : κ' → M.F)
    (hx : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 a b (x i) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (x i))
    (hy : ∀ k, FilteredRingGrading.WittSubspacePointsNs4 a b (y k) ∧ FilteredRingGrading.WittSubspacePointsNs4 a b' (y k)) (v : Matrix ρ κ K) (v' : Matrix ρ κ' K)
    (α : κ → ℝ) (β : κ' → ℝ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, CoreArithmeticNs170.Sub.suppSumDef (fun r => v' r k) ((y k ⊞₂ b).step (β k)))) =
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) ((x i).step (α i))) ⊔
      (⨆ k, CoreArithmeticNs170.Sub.suppSumDef (fun r => v' r k) ((y k ⊞₂ b').step (β k)))) :=
  CoreArithmeticProdNs.convex_measure_prop_of_matrix_lem_34 h h' x y hx hy (fun i r => v r i) (fun k r => v' r k) α β

end PlacedTensorLiouville.MatrixLinearNs370
