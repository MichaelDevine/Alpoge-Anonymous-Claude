module

public import Proofs.ConvexMeasure.TensorLiouvilleNs48ConvexMeasureLe
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

private theorem tensor_liouville_eq_lem_100 {L : Type} [CoreArithmeticExtendNs4 L] (z : FilteredRingGrading L) :
    z.schemes_curves_eq_lem_2 = (FilteredRingGrading.complex_analytic_eq_lem_698 z 0).map fun q => q.1 - q.2 := by
  have e := congrArg (Measure.map fun q : ℝ × ℝ => 2 * q.1 - q.2) (FilteredRingGrading.measurable_eq_lem_184 z 0)
  rw [convex_measure_eq_lem_2852, FilteredRingGrading.convex_measure_mem_lem_276, Measure.map_map, Measure.map_map] at e
  · simpa only [Function.comp_def, two_mul, add_sub_cancel_right, add_sub_add_left_eq_sub,
      Measure.map_id'] using e
  all_goals fun_prop

section IsSumExistsPred46

variable {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F} (h : ConvexMeasureNs826.TensorLiouvilleNs98 d V V')
include h

theorem tensor_liouville_eq_lem_130 (x : M.F) : (d.convexMeasureDef_370 x ⊞₂ V').schemes_curves_eq_lem_2 = convexMeasureDef_448 x V := by
  have e := convex_measure_eq_lem_5168 V' (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 V)
    (h.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_5946 (h.polynomial_rings_prop_lem_2038 x).symm (h.polynomial_rings_prop_lem_2038 V).symm)
  rw [h.matrix_linear_eq_lem_3368] at e
  rw [tensor_liouville_eq_lem_100, ← convexMeasureDef_448, e, convexMeasureDef_448, convexMeasureDef_448]
  exact congrArg _ (FilteredRingGrading.convex_measure_eq_lem_1730 _ _ _ (h.integral_eq_lem_164 x).le)

theorem convex_measure_eq_of_zmod_lem_116 (x y : M.F) : dist (d.convexMeasureDef_370 x ⊞₂ V') (d.convexMeasureDef_370 y ⊞₂ V') = convexMeasureDef_746 V x y := by
  rw [h.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_7224 (h.polynomial_rings_prop_lem_2038 x).symm (h.polynomial_rings_prop_lem_2038 y).symm, h.tensor_liouville_eq_lem_672]
  rfl

theorem tensor_liouville_eq_lem_422 (u : M.F) : d.convexMeasureDef_370 (u ⊞₂ V) ⊞₂ V' = d.convexMeasureDef_370 u := by
  rw [d.core_arithmetic_eq_lem_24402 (h.integral_eq_lem_164 u), h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 (h.polynomial_rings_prop_lem_2038 u)]

theorem abs_integral_le_lem_10 (x : M.F) (A : ℝ) : dist (d.convexMeasureDef_370 x ⊞₂ V') ((d.convexMeasureDef_370 x ⊞₂ V').convex_measure_le_lem_8 A.toNNReal) ^ 2
    ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂convexMeasureDef_448 x V := by
  rw [FilteredRingGrading.measurable_abs_integral_le_lem_2, tensor_liouville_eq_lem_130 h]
  exact integral_mono (integrable_abs_eq_lem (integral_eq_lem_28 _ _) _)
    (integrable_abs_eq_lem (integral_eq_lem_28 _ _) A) fun t => by gcongr; exact Real.le_coe_toNNReal A

end IsSumExistsPred46

theorem tensor_liouville_eventually_lem_70 {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{0} K}
    (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 P N) {Γ : Type} [Group Γ] (H : I → Subgroup Γ)
    (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i) (b : ∀ i, ConvexMeasureNs826.ConvexMeasureNs1594 (H i) (P i)) :
    ∃ (B : ConvexMeasureNs826.ConvexMeasureNs1594 Γ N) (π : Γ → ∀ i, H i), (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.IsSubmoduleIffPred S) =
        U.IsSubmoduleIffPred fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨c, hc⟩ := U.convex_measure_eq_lem_5202 b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g =>
    (hH g).mono fun i h => by simp [π, h]
  have mul : ∀ g h, c.hom (π (g * h)) = c.hom (π g * π h) := fun g h => CoreArithmeticNs170.Hom.ext fun ι _ A => by
    obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 A
    rw [hc, hc]
    refine U.core_arithmetic_eq_lem_25524 ((((hπ g).and (hπ h)).and (hπ (g * h))).mono fun i e => ?_)
    rw [(Subtype.ext (by rw [e.2, Pi.mul_apply, Subgroup.coe_mul, e.1.1, e.1.2]) :
      π (g * h) i = (π g * π h) i)]
  refine ⟨⟨⟨fun g => c.hom (π g), fun ι _ A => ?_,
    fun g h ι _ A => by rw [mul]; exact c.mul _ _ ι A⟩, fun g => c.matrixLinearDef_900 (π g)⟩, π, hπ,
    fun g ι _ S => hc (π g) ι S⟩
  rw [show π 1 = 1 from funext fun i => Subtype.ext (by simp [π])]; exact c.one ι A

end PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
