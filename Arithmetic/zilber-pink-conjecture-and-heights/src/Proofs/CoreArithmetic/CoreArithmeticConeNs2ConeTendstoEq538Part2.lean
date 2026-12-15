module
public import Proofs.CoreArithmetic.CoreArithmeticConeNs2NodeTendstoPrimeNePart2

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs2
open CoreArithmeticNs3666 ConvexMeasureNs2026

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] {α : Type*} {l : Filter α}

theorem tendsto_eq_lem_538 {c : ℝ≥0} (hc : c ≠ 0) {x y : X} (h : c • x = c • y) : x = y := by
  simpa [smul_smul, inv_mul_cancel₀ hc] using congrArg (c⁻¹ • ·) h

theorem tendsto_eq_lem_180 {c : α → ℝ≥0} {c' : ℝ≥0} {x : α → X} {x' : X} (hc : Tendsto c l (𝓝 c'))
    (hx : Tendsto x l (𝓝 x')) : Tendsto (fun i => c i • x i) l (𝓝 (c' • x')) := by
  rw [tendsto_iff_dist_tendsto_zero] at hx ⊢
  have hc' := NNReal.tendsto_coe.2 hc
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => (dist_triangle _ (c i • x') _).trans_eq
    (by rw [tensor_liouville_eq_lem_858, abs_eq_fld])) ?_
  simpa using (hc'.mul hx).add ((hc'.sub_const (c' : ℝ)).abs.mul_const (dist x' 0))

theorem tendsto_eq_lem_238 [CoreArithmeticNs176 X] {x y : α → X} {x' y' : X} (hx : Tendsto x l (𝓝 x')) (hy : Tendsto y l (𝓝 y')) :
    Tendsto (fun i => x i ⊞₂ y i) l (𝓝 (x' ⊞₂ y')) := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
  exact tendsto_eq_lem_180 tendsto_const_nhds
    (CoreArithmeticNs176.tendsto_eq_lem_56 hx hy tendsto_const_nhds (fun _ => h) h)
end Cone

theorem tendsto_eq_of_prime_lem_4 (p : ℕ) [Fact p.Prime] (a : ℝ≥0) :
    Tendsto (fun f : ℕ => (⌊(a : ℝ) * p ^ f⌋₊ / p ^ f : ℝ≥0)) atTop (𝓝 a) := by
  rw [← NNReal.tendsto_coe]
  push_cast
  exact (tendsto_nat_floor_mul_div_atTop a.2).comp (tendsto_prime_eq_lem_2 p)

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem core_arithmetic_prop_lem_1526 {M' : ConvexMeasureNs826.{0} K} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M M') {z : M.F} {R : ℕ} (h : ConvexMeasureNs836 z R) :
    ConvexMeasureNs836 (d.convexMeasureDef_370 z) R := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106]
  · exact congrArg _ (h1 a)
  · rw [h2, d.convex_measure_eq_lem_4392]
  · rw [h3, d.matrix_eq_lem_420]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticConeNs2
