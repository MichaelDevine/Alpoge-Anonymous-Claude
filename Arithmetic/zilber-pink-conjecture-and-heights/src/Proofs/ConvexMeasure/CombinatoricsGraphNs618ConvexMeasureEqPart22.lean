module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {a b c e : ℕ → ℝ → ℝ≥0} {E₁ E₂ : towerBound → ZMod (p ^ n)}

omit [Fact p.Prime] [W.IsDense] in
theorem convex_measure_eq_lem_1962 (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) : ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨polynomial_rings_lt_lem_106, ⟨A, hA⟩, polynomial_rings_eq_lem_5864, ha4⟩ := ha
  obtain ⟨hb1, ⟨B, hB⟩, h_mem_hyp_4052, h_step_hyp_38566⟩ := hb
  refine ⟨fun m => (polynomial_rings_lt_lem_106 m).add (hb1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (polynomial_rings_eq_lem_5864 m μ) (h_mem_hyp_4052 m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, ha4 m hm, h_step_hyp_38566 m hm, add_zero]

theorem convex_measure_eq_of_zmod_lem_358 (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hb : ConvexMeasureNs1910 n b) (he : ConvexMeasureNs1910 n e)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodDef_164 S n a c E₁ E₂ v) (zmodDef_164 S n b e E₁ E₂ v) ^ 2 = finrankSubmoduleLogDef p n a b + finrankSubmoduleLogDef p n c e := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  have h1 := MatrixLinearNs1134.computable_eq_lem_10 hl
  have h2 := MatrixLinearNs1134.snd hl
  have fx := fun {x : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) => ((S.abs_prop_lem_10 h1).2 _ (abs_mem_lem_258 S (E := absZmodDef_14 E₁ E₂ v) hx)).2
  have polynomial_rings_eq_lem_7266 := fun {x : ℕ → ℝ → ℝ≥0} (hx : ConvexMeasureNs1910 n x) => ((S.abs_prop_lem_10 h2).2 _ (abs_mem_lem_258 S (E := absZmodDef_26 E₁ E₂ v) hx)).2
  have hsum : ConvexMeasureConeNs14 (primeZmodDef_20 S n a (absZmodDef_14 E₁ E₂ v) ⊞₂ primeZmodDef_20 S n b (absZmodDef_14 E₁ E₂ v)) := by
    rw [← convex_measure_eq_lem_6886 S ha hb h1]
    exact (convex_measure_eq_lem_180 S (convex_measure_eq_lem_1962 ha hb)).coreArithmeticDef_824 _ h1
  obtain ⟨hd, -, -⟩ := convex_measure_eq_lem_7626 (MatrixLinearNs1134.mvpoly_poly_val_le_lem hl) ((convex_measure_eq_lem_180 S ha).coreArithmeticDef_824 _ h1) ((convex_measure_eq_lem_180 S hb).coreArithmeticDef_824 _ h1) hsum
    (fx ha) (fx hb) (polynomial_rings_eq_lem_7266 hc) (polynomial_rings_eq_lem_7266 he)
  simp only [zmodDef_164, convexMeasureDef_462]
  rw [hd, convex_measure_eq_lem_4504 S ha hb h1, convex_measure_eq_lem_4504 S hc he h2]

end AnalyticZeroFree.Cone.ConvexMeasureNs794
