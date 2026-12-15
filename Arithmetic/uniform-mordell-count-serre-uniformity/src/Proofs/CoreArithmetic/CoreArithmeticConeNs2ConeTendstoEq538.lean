module

public import Proofs.CoreArithmetic.CoreArithmeticConeNs2NodeTendstoPrimeNe

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs2
open CoreArithmeticNs3666 ConvexMeasureNs2026

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {α : Type*} {l : Filter α}

theorem tendsto_eq_lem_538 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  rw [← inv_smul_smul₀ hc x, h, inv_smul_smul₀ hc]

theorem tendsto_eq_lem_180 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) :=
  (CoreArithmeticNs3666.convex_measure_eq_zero_of_cont_lem.tendsto (c', x')).comp (hc.prodMk_nhds hx)

theorem tendsto_eq_lem_238 [CoreArithmeticNs176 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) :=
  (convex_measure_le_of_cont_lem_2.tendsto (x', y')).comp (f := fun i => (x i, y i)) (hx.prodMk_nhds hy)
end Cone

theorem tendsto_eq_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.coe_nonneg).comp (tendsto_prime_eq_lem_2 p)

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_prop_lem_1526 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) :
    ConvexMeasureNs836 (d.convexMeasureDef_370 z) R :=
  ⟨fun a => congrArg (d.matrixLinearDef_1292 Unit) (h.1 a), (congrArg (d.matrixLinearDef_1292 Unit) h.2.1).trans (d.convex_measure_eq_lem_4392 Unit),
    (congrArg (d.matrixLinearDef_1292 Unit) h.2.2).trans (FilteredRingGrading.convex_measure_eq_lem_2476 _ (d.matrix_linear_eq_lem_8036 Unit))⟩

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs2
