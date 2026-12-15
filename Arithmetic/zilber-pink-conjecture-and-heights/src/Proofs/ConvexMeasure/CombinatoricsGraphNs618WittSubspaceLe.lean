module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegralMemPart5

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs1284
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureFrameNs

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M)

theorem witt_subspace_le_of_matrix_zmod_lem (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, ConvexMeasureNs1140 p γ → MatrixLinearProductsNs B γ (y v)) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, ConvexMeasureNs1140 p (d v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v)) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ d' c' : OnePoint (ZMod p) → ℝ → ℝ≥0, (∀ v, ConvexMeasureNs1140 p (d' v)) ∧ (∀ v, ConvexMeasureNs1140 p (c' v)) ∧
      (∀ v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(d' v μ : ℝ) - d v μ| ≤ δ * p ∧ |(c' v μ : ℝ) - c v μ| ≤ δ * p) ∧
      norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => (matrix_linear_prop_of_mvpoly_poly_lem_16 B (d' v) v ⊞₂ V B (c' v)) ⊞₂ y v) s) ^ 2 =
        ∫ μ, contSumZmodDef N d' c' μ ∂B.m + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  classical
  choose h_step_hyp_37768 nd h_step_hyp_60974 hd' using fun v => measurable_abs_exists_lem_4 (hd v) hδ
  choose h_step_hyp_27124 core_arithmetic_le_lem_4224 h_step_hyp_52656 hc' using fun v => measurable_abs_exists_lem_4 (hc v) hδ
  let π : ℝ → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) := fun μ => (fun v => h_step_hyp_37768 v μ, fun v => h_step_hyp_27124 v μ)
  have hπ : Measurable π := (Measurable.of_eval fun v => h_step_hyp_60974 v).prodMk (Measurable.of_eval fun v => h_step_hyp_52656 v)
  let γ : (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ → ℝ≥0 := fun i =>
    (π ⁻¹' {i}).indicator Real.toNNReal
  have hγ : ∀ i, ConvexMeasureNs1140 p (γ i) := fun i => ConvexMeasureNs1140.polynomial_rings_eq_lem_6.convex_measure_prop_of_measurable_lem_4 (hπ (measurableSet_singleton i))
  have hdisj : ∀ i j, i ≠ j → ∀ μ, γ i μ * γ j μ = 0 := by
    intro i j hij μ
    by_cases hμ : π μ = i
    · have hj : π μ ≠ j := hμ ▸ hij
      simp [γ, Set.indicator, hj]
    · simp [γ, Set.indicator, hμ]
  let S := (Fintype.piFinset fun v => Finset.range (nd v)) ×ˢ (Fintype.piFinset fun v => Finset.range (core_arithmetic_le_lem_4224 v))
  let a : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.1 v : ℝ≥0) * δ
  let b : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0 := fun v i => (i.2 v : ℝ≥0) * δ
  have zmodDef_48 : ∀ (w : OnePoint (ZMod p) → (OnePoint (ZMod p) → ℕ) × (OnePoint (ZMod p) → ℕ) → ℝ≥0) v μ, π μ ∈ S →
      (∑ i ∈ S, w v i • γ i) μ = w v (π μ) * μ.toNNReal := by
    intro w v μ hS
    rw [Finset.sum_apply, Finset.sum_eq_single (π μ)]
    · simp [γ, Set.indicator]
    · intro i _ hi
      simp [γ, Set.indicator, Ne.symm hi]
    · exact fun h => absurd hS h
  refine ⟨fun v => ∑ i ∈ S, a v i • γ i, fun v => ∑ i ∈ S, b v i • γ i, fun v => sum_mem_lem_248 γ hγ (a v) S,
    fun v => sum_mem_lem_248 γ hγ (b v) S, ?_, sum_mem_of_zmod_lem_22 B N s hy γ (fun i => π ⁻¹' {i}) (fun i => rfl) hγ hdisj a b S⟩
  intro v μ hμ
  have hS : π μ ∈ S := by
    simp only [S, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun v => (hd' v μ hμ).1, fun v => (hc' v μ hμ).1⟩
  have hμ0 : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ (by linarith [hμ.1])
  beta_reduce
  rw [zmodDef_48 a v μ hS, zmodDef_48 b v μ hS]
  simp only [a, b, π, NNReal.coe_mul, NNReal.coe_natCast, hμ0]
  exact ⟨by rw [abs_sub_comm]; exact (hd' v μ hμ).2, by rw [abs_sub_comm]; exact (hc' v μ hμ).2⟩

end AnalyticZeroFree.Cone.ConvexMeasureNs1284
