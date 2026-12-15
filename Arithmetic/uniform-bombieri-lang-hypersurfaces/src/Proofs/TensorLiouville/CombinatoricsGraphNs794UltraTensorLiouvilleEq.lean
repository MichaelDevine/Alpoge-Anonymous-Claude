module

public import Proofs.TensorLiouville.MatrixLinearNs370UltraSumLe942
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794OneConvexMeasure904
public import Proofs.TensorLiouville.PlacedTensorLiouvilleConvexMeasure2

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

theorem tensor_liouville_eq_lem_958 (hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y) (h : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (x i) (y i)) : FilteredRingGrading.ConvexMeasureShiftNs (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 y) := by
  rw [FilteredRingGrading.ConvexMeasureShiftNs, ← (U.tensor_liouville_eq_lem_670 hx hy).2, funext h]
  exact (U.tendsto_eq_lem_6 0).2

theorem tensor_liouville_prop_lem_194 (hy : FilteredRingGrading.TensorLiouvilleNs82 𝒰 y) (hz : FilteredRingGrading.TensorLiouvilleNs82 𝒰 z) (o : ∀ i, FilteredRingGrading.ConvexMeasureShiftNs (x i) (y i))
    (h : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 (x i) (y i) (z i)) : FilteredRingGrading.WittSubspacePointsNs4 (U.convexMeasureDef_2 x) (U.convexMeasureDef_2 y) (U.convexMeasureDef_2 z) := by
  have lim := (U.tendsto_eq_lem_540 hz hx).add (U.tendsto_eq_lem_540 hz hy)
  simp only [fun i => ((o i).polynomial_rings_iff_lem_330 (z i)).1 (h i)] at lim
  exact ((tensor_liouville_eq_lem_958 U hx hy o).polynomial_rings_iff_lem_330 _).2 (tendsto_nhds_unique lim tendsto_const_nhds)

theorem tensor_liouville_le_lem_18 {g : ℝ} (hg : 0 < g) {m : ℝ≥0∞} (hm : m ≠ ∞) (h : ∀ᶠ i in (𝒰 : Filter I), CoreArithmeticNs48 (x i).schemes_curves_eq_lem_2 g m)
    (a : ℝ) : (U.convexMeasureDef_2 x).schemes_curves_eq_lem_2 {a} ≤ m := by
  have up : (U.convexMeasureDef_2 x).step a ≤ U.cls fun i => (x i).step (a - g / 2) :=
    (U.tensor_liouville_mem_lem_18 hx a).trans_le (iInf₂_le _ (by simpa using hg))
  have low : (U.cls fun i => (x i).step (a - g / 2 + g)) ≤ (U.convexMeasureDef_2 x).step (a - g / 2 + g) := by
    rw [U.tensor_liouville_mem_lem_18 hx]
    exact le_iInf₂ fun b hb => OrderHomClass.mono U.cls fun i => (x i).anti (le_of_lt hb)
  have bound := le_of_tendsto (b := m.toReal) ((U.tendsto_eq_lem_292 fun i => (x i).step (a - g / 2)).sub
    (U.tendsto_eq_lem_292 fun i => (x i).step (a - g / 2 + g))) (h.mono fun i hi => by
      rw [← convex_measure_eq_lem_734 (x i) (by linarith)]
      exact ENNReal.toReal_mono hm (hi _))
  have sub : ({a} : Set ℝ) ⊆ Set.Ico a (a - g / 2 + g) := by simp; linarith
  refine (measure_mono sub).trans ((ENNReal.toReal_le_toReal (measure_ne_top _ _) hm).1 ?_)
  rw [← measureReal_def, convex_measure_eq_lem_734 _ (by linarith)]
  linarith [FilteredRingGrading.convex_measure_le_lem_2072 up, FilteredRingGrading.convex_measure_le_lem_2072 low]
end Ultra

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K] {L : OnePoint K → CoreArithmeticNs2402 M} {I : Type} {𝒰 : Ultrafilter I} {r : I → ℝ} {ν : I → Measure ℝ}
  (S : ∀ i, MatrixLinearNs1402 p L (r i) (ν i)) {ρ : ℝ≥0} (hr : ∀ i, r i ≤ ρ)
include hr

theorem tensor_liouville_eq_lem_772 (s : OnePoint K) : FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => (S i).T s := fun ε hε => by
  obtain ⟨A, hA⟩ := ((FilteredRingGrading.tendsto_abs_integral_eq_lem_2 (L s)).eventually (ge_mem_nhds (half_pos hε))).exists
  refine ⟨A + ρ, .of_forall fun i => ?_⟩
  obtain ⟨y, hy, sum_ne_zero_of_abs_lem⟩ := (S i).tail s A
  have := FilteredRingGrading.convex_measure_le_lem_3614 (x := (S i).T s) (R := A + ρ) (hy.mono (by push_cast; linarith [hr i]))
  linarith

include S in
theorem core_arithmetic_eventually_lem_4 (MatrixLinearNs2798 : ∀ n : ℕ, ∃ g > 0, ∀ᶠ i in (𝒰 : Filter I), CoreArithmeticNs48 (ν i) g (2⁻¹ ^ n))
    [∀ i, SFinite (ν i)] (hM : M.mass_2 = 1) : ∃ (M' : ConvexMeasureNs826.{0} K) (φ : M.toCoreArithmeticNs170.Hom M'.toCoreArithmeticNs170)
      (hφ : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := M') (φ.app Unit A) = matrixLinearDef_900 A) (L' : OnePoint K → CoreArithmeticNs2402 M'),
      ConvexMeasureNs512 p L' ∧ IsConvexMeasureEqZeroPred12 p L' ∧ (∀ s, dist (L' s) (matrix_linear_prop_lem_2170 φ hφ (L s)) ≤ ρ) ∧
      ∀ y, IsConvexMeasureEqPred28 L y → IsConvexMeasureEqPred28 L' (matrix_linear_prop_lem_2170 φ hφ y) := by
  have hC : ∀ i, (S i).N.mass_2 ≤ 1 := fun i => (S i).mass.le
  obtain ⟨M', ⟨U⟩⟩ := ConvexMeasureStruct94 𝒰 (fun i => (S i).N) 1 hC
  have tensor_liouville_eq_lem_620 := tensor_liouville_eq_lem_772 (𝒰 := 𝒰) S hr
  have hφ := U.tensor_liouville_prop_lem_48 (.of_forall fun i => convex_measure_eq_lem_4046 (S i).φ (S i).prop_fld_1122) Unit
  have h_eq_hyp_1470 : ∀ y, FilteredRingGrading.TensorLiouvilleNs82 𝒰 fun i => matrix_linear_prop_lem_2170 (S i).φ (S i).prop_fld_1122 y := fun y =>
    .tensor_liouville_prop_lem_118 (.of_forall fun i => FilteredRingGrading.convex_measure_eq_lem_2496 _ _ _ y)
  have diag : ∀ y, matrix_linear_prop_lem_2170 _ hφ y = U.convexMeasureDef_2 fun i => matrix_linear_prop_lem_2170 (S i).φ (S i).prop_fld_1122 y := fun y =>
    (U.tensorLiouvilleDef_124 Unit).tensor_liouville_eq_lem_200 _ _ _ _ _ _ (fun _ => rfl) y
  refine ⟨M', _, hφ, fun s => U.convexMeasureDef_2 fun i => (S i).T s, ⟨fun s s' h => ?_, fun s => ?_⟩,
    fun s a => ?_, fun s => ?_, fun y => convex_measure_prop_lem_826 p fun s s' h k => ?_⟩
  · exact tensor_liouville_eq_lem_958 _ (tensor_liouville_eq_lem_620 _) (tensor_liouville_eq_lem_620 _) fun i => (S i).matrix_linear_eq_lem_12798.matrix_linear_eq_lem_3368 s s' h
  · rw [tensor_liouville_eq_lem_836 p _ _ U hC (fun v i => (S i).T v) fun v _ => tensor_liouville_eq_lem_620 v]
    simp only [fun i => (S i).matrix_linear_eq_lem_12798.injDef_56 s]
  · have : IsProbabilityMeasure (L (linear_recurrence_le_lem p s)).schemes_curves_eq_lem_2 := isProbabilityMeasure_iff_real.2 ((FilteredRingGrading.convex_measure_eq_lem_3834 _).trans hM)
    refine le_zero_iff.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by simp))
      fun n => ?_)
    obtain ⟨g, hg, h⟩ := MatrixLinearNs2798 n
    exact tensor_liouville_le_lem_18 _ (tensor_liouville_eq_lem_620 _) hg (by simp) (h.mono fun i hi => (S i).law _ ▸ hi.convex_measure_prop_lem_1540 _) a
  · rw [diag]
    exact le_of_tendsto' ((U.tensorLiouvilleDef_124 Unit).tendsto_eq_lem_554 (tensor_liouville_eq_lem_620 s) (h_eq_hyp_1470 _)) fun i => ((S i).dist_le s).trans (hr i)
  · rw [diag]
    exact tensor_liouville_prop_lem_194 _ (tensor_liouville_eq_lem_620 _) (tensor_liouville_eq_lem_620 _) (h_eq_hyp_1470 y) (fun i => (S i).matrix_linear_eq_lem_12798.matrix_linear_eq_lem_3368 s s' h) fun i => (S i).polynomial_rings_prop_lem_2038 s s' y h k
end PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs794
