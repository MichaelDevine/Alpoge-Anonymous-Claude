module
public import Proofs.TensorLiouville.MatrixLinearNs370UltraPolynomialRingsLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794OneConvexMeasure904Part2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasure2Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
open CoreArithmeticNs3666 ConvexMeasureNs2026 CoreArithmeticNs170 ConvexMeasureNs826

section Ultra
universe u
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CoreArithmeticExtendNs4 (L i)] {N : Type u} [CoreArithmeticExtendNs4 N]
  (U : CoreArithmeticExtendNs4.TensorLiouvilleNs12 𝒰 L N) {x y z : ∀ i, FilteredRingGrading (L i)} (hx : FilteredRingGrading.TensorLiouvilleNs82 𝒰 x)
include hx

theorem tensor_liouville_eq_lem_958 (hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y) (h : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (x i) (y i)) : FilteredRingGrading.ConvexMeasureShiftNs (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 y) :=
  (U.tensor_liouville_eq_lem_670 hx hy).2.symm.trans ((U.artin_galois_eventually_lem_74 (.of_forall h)).trans (U.tendsto_eq_lem_6 0).2)

theorem tensor_liouville_prop_lem_194 (hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y) (hz : FilteredRingGrading.TensorLiouvilleNs82 𝒰 z) (o : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (x i) (y i))
    (h : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 (x i) (y i) (z i)) : FilteredRingGrading.WittSubspacePointsNs4 (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 y) (U.convexMeasureDef_2 z) :=
  ((tensor_liouville_eq_lem_958 U hx hy o).polynomial_rings_iff_lem_330 _).2 <| tendsto_nhds_unique ((U.tendsto_eq_lem_540 hz hx).add (U.tendsto_eq_lem_540 hz hy))
    (tendsto_const_nhds.congr fun i => (((o i).polynomial_rings_iff_lem_330 _).1 (h i)).symm)

theorem tensor_liouville_le_lem_18 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞)
    (h : ∀ᶠ i in (𝒰 : Filter I), CoreArithmeticNs48 (x i).schemes_curves_eq_lem_2 g m)
    (a : ℝ) : (U.convexMeasureDef_2 x).schemes_curves_eq_lem_2 {a} ≤ m := by
  set c := a + g / 2 with hc
  have top : (U.convexMeasureDef_2 x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.tensor_liouville_mem_lem_18 hx a).le.trans (iInf₂_le _ (by simp only [Set.mem_Iio]; linarith))
  have bot : (U.cls fun i => (x i).step c) ≤ (U.convexMeasureDef_2 x).step c := (U.tensor_liouville_mem_lem_18 hx c).ge.trans'
    (le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (Set.mem_Iio.1 hb).le)
  have le : (U.convexMeasureDef_2 x).schemes_curves_eq_lem_2.real (Set.Ico a c) ≤ m.toReal := by
    rw [convex_measure_eq_lem_734 _ (by linarith [hc])]
    refine (sub_le_sub (ConvexMeasureNs2062.convex_measure_le_lem_2072 top) (ConvexMeasureNs2062.convex_measure_le_lem_2072 bot)).trans (le_of_tendsto
      ((U.tendsto_eq_lem_292 _).sub (U.tendsto_eq_lem_292 fun i => (x i).step c)) (h.mono fun i hi => ?_))
    rw [← convex_measure_eq_lem_734 _ (by linarith [hc]), show c = a - g / 2 + g by rw [hc]; ring]
    exact ENNReal.toReal_mono hm (hi _)
  calc (U.convexMeasureDef_2 x).schemes_curves_eq_lem_2 {a} ≤ (U.convexMeasureDef_2 x).schemes_curves_eq_lem_2 (Set.Ico a c) := measure_mono (by simp [c, hg])
    _ ≤ m := by rw [← ofReal_measureReal, ← ENNReal.ofReal_toReal hm]; exact ENNReal.ofReal_le_ofReal le
end Ultra

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → CoreArithmeticNs2402 M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, MatrixLinearNs1402 p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem tensor_liouville_eq_lem_772 (s : OnePoint K) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => (S i).T s := by
  refine FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_4 fun ε hε => ?_
  obtain ⟨A, hA⟩ := FilteredRingGrading.TensorLiouvilleNs82.tensor_liouville_prop_lem_118 (𝒰 := 𝒰) (x := fun _ => L s) (.of_forall fun _ => rfl) ε hε
  choose y hy hd using fun i => (S i).tail s A
  refine ⟨y, .convex_measure_prop_lem_4 (A + ρ) (.of_forall fun i => FilteredRingGrading.ConvexMeasureNs78.convex_measure_le_lem_2782 ((hy i).mono ?_)),
    hA.mono fun i e => (hd i).trans e⟩
  push_cast; linarith [hr i]

include S in
theorem core_arithmetic_eventually_lem_4 (MatrixLinearNs2798 : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), CoreArithmeticNs48 (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.mass_2 = 1) : ∃ (M' : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
      (hφ : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := M') (φ.app Unit A) = matrixLinearDef_900 A) (L' : OnePoint K → CoreArithmeticNs2402 M'),
      ConvexMeasureNs512 p L' ∧ IsConvexMeasureEqZeroPred12 p L' ∧ (∀ s, dist (L' s) (matrix_linear_prop_lem_2170 φ hφ (L s)) ≤ ρ) ∧
      ∀ y, IsConvexMeasureEqPred28 L y → IsConvexMeasureEqPred28 L' (matrix_linear_prop_lem_2170 φ hφ y) := by
  obtain ⟨N, ⟨U⟩⟩ := ConvexMeasureNs826.ConvexMeasureStruct94 𝒰 (fun i => (S i).N) 1 fun i => (S i).mass.le
  have hφ : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) ((U.IsTensorLiouvilleEqPred6 fun i => (S i).φ).app Unit A) = matrixLinearDef_900 A := fun A => by
    rw [U.tensor_liouville_eq_lem_454, U.surj_eq_lem_26, tensor_liouville_eq_lem_56 (g := fun _ => matrixLinearDef_900 A) (.of_forall fun i => (S i).prop_fld_1122 A), tensor_liouville_eq_lem_642]
  have mvpoly_poly_coeff_eq_lem_106 (y : CoreArithmeticNs2402 M) : matrix_linear_prop_lem_2170 _ hφ y = U.convexMeasureDef_2 fun i => matrix_linear_prop_lem_2170 (S i).φ (S i).prop_fld_1122 y :=
    (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_200 _ _ _ _ _ _ (fun _ => rfl) y
  have tensor_liouville_eq_lem_620 (y : CoreArithmeticNs2402 M) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => matrix_linear_prop_lem_2170 (S i).φ (S i).prop_fld_1122 y :=
    .tensor_liouville_prop_lem_118 (.of_forall fun i => convex_measure_eq_lem_1608 _ _ y)
  have matrix_linear_eq_lem_3368 s s' (ne : s ≠ s') :=
    tensor_liouville_eq_lem_958 (U.tensorLiouvilleDef_124 Unit) (tensor_liouville_eq_lem_772 S hr _) (tensor_liouville_eq_lem_772 S hr _) fun i => (S i).matrix_linear_eq_lem_12798.matrix_linear_eq_lem_3368 s s' ne
  have : ∀ s, IsProbabilityMeasure (L s).schemes_curves_eq_lem_2 := fun s =>
    isProbabilityMeasure_iff_real.2 ((FilteredRingGrading.convex_measure_eq_lem_3834 _).trans hM)
  refine ⟨N, _, hφ, fun s => U.convexMeasureDef_2 fun i => (S i).T s, ⟨matrix_linear_eq_lem_3368, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => ?_⟩
  · exact (tensor_liouville_eq_lem_836 p _ _ U (fun i => (S i).mass.le) (fun v i => (S i).T v) fun v _ => tensor_liouville_eq_lem_772 S hr v).trans
      (congrArg U.convexMeasureDef_2 (funext fun i => (S i).matrix_linear_eq_lem_12798.injDef_56 s))
  ·
    refine nonpos_iff_eq_zero.1 (ge_of_tendsto'
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2⁻¹ : ℝ≥0∞) < 1)) fun n => ?_)
    obtain ⟨g, hg, h⟩ := MatrixLinearNs2798 n
    exact tensor_liouville_le_lem_18 (U.tensorLiouvilleDef_124 Unit) (tensor_liouville_eq_lem_772 S hr _) hg (ENNReal.pow_ne_top (by norm_num))
      (h.mono fun i e => by rw [(S i).law]; exact e.convex_measure_prop_lem_1540 _) a
  · rw [mvpoly_poly_coeff_eq_lem_106]
    exact le_of_tendsto ((U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_554 (tensor_liouville_eq_lem_772 S hr s) (tensor_liouville_eq_lem_620 _))
      (.of_forall fun i => ((S i).dist_le s).trans (hr i))
  · rw [mvpoly_poly_coeff_eq_lem_106]
    exact convex_measure_prop_lem_826 p fun s s' ne k => tensor_liouville_prop_lem_194 _ (tensor_liouville_eq_lem_772 S hr _) (tensor_liouville_eq_lem_772 S hr _) (tensor_liouville_eq_lem_620 y)
      (fun i => (S i).matrix_linear_eq_lem_12798.matrix_linear_eq_lem_3368 s s' ne) fun i => (S i).polynomial_rings_prop_lem_2038 s s' y ne k
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
