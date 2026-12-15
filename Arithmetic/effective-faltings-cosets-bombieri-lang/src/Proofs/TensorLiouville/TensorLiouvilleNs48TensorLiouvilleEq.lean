module

public import Proofs.ConvexMeasure.TensorLiouvilleNs48IntegralEq28
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouvilleExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

section IsSumExistsPred46
variable {d : ConvexMeasureNs826.ConvexMeasureNs2184 M N} {V : M.F} {V' : N.F} (h : ConvexMeasureNs826.TensorLiouvilleNs98 d V V')
include h

theorem tensor_liouville_eq_lem_130 (x : M.F) : (d.convexMeasureDef_370 x ⊞₂ V').schemes_curves_eq_lem_2 = convexMeasureDef_448 x V := by
  have pair : FilteredRingGrading.complex_analytic_eq_lem_698 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 V) = FilteredRingGrading.complex_analytic_eq_lem_698 x V := FilteredRingGrading.convex_measure_eq_lem_1730 _ _ _ (h.integral_eq_lem_164 x).le
  have back : d.convexMeasureDef_370 V ⊞₂ (d.convexMeasureDef_370 x ⊞₂ V') = d.convexMeasureDef_370 x := by
    rw [convex_measure_eq_lem_5090]; exact h.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_4070 (h.polynomial_rings_prop_lem_2038 x).symm
  have sum := FilteredRingGrading.measurable_eq_lem_184 (d.convexMeasureDef_370 V) (d.convexMeasureDef_370 x ⊞₂ V')
  rw [back] at sum
  rw [convexMeasureDef_448, ← pair, FilteredRingGrading.measurable_tendsto_mono_eq_lem, sum, ← FilteredRingGrading.convex_measure_eq_lem_2862 (d.convexMeasureDef_370 V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem convex_measure_eq_of_zmod_lem_116 (x y : M.F) : dist (d.convexMeasureDef_370 x ⊞₂ V') (d.convexMeasureDef_370 y ⊞₂ V') = convexMeasureDef_746 V x y := by
  rw [h.matrix_linear_eq_lem_3368.symm.convex_measure_eq_lem_7224 (h.polynomial_rings_prop_lem_2038 x).symm (h.polynomial_rings_prop_lem_2038 y).symm, core_arithmetic_eq_lem_7428 h]

theorem tensor_liouville_eq_lem_422 (u : M.F) : d.convexMeasureDef_370 (u ⊞₂ V) ⊞₂ V' = d.convexMeasureDef_370 u := by
  rw [d.core_arithmetic_eq_lem_24402 (h.integral_eq_lem_164 u), h.matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 (h.polynomial_rings_prop_lem_2038 u)]

theorem abs_integral_le_lem_10 (x : M.F) (A : ℝ) :
    dist (d.convexMeasureDef_370 x ⊞₂ V') ((d.convexMeasureDef_370 x ⊞₂ V').convex_measure_le_lem_8 A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂convexMeasureDef_448 x V := by
  rw [FilteredRingGrading.measurable_abs_integral_le_lem_2, tensor_liouville_eq_lem_130 h]
  refine integral_mono (integrable_abs_eq_lem (integral_eq_lem_28 x V) _) (integrable_abs_eq_lem (integral_eq_lem_28 x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end IsSumExistsPred46

theorem tensor_liouville_eventually_lem_70 {I : Type} {𝒰 : Ultrafilter I} {P : I → ConvexMeasureNs826.{0} K} (U : ConvexMeasureNs826.TensorLiouvilleNs12 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, ConvexMeasureNs826.ConvexMeasureNs1594 (H i) (P i)) : ∃ (B : ConvexMeasureNs826.ConvexMeasureNs1594 Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.IsSubmoduleIffPred S) = U.IsSubmoduleIffPred fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.convex_measure_eq_lem_5202 b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.surj_eq_lem_48 S
    rw [hB, hB]
    exact U.core_arithmetic_eq_lem_25524 (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.matrixLinearDef_900 (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end PlacedTensorLiouville.MatrixLinearNs370.TensorLiouvilleNs48
