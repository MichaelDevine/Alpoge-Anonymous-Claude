module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

theorem core_arithmetic_eq_of_zmod_lem_224 {q₀ q' : ℕ} [NeZero q₀] [NeZero q'] {X : towerBound → ZMod q₀} {Y : towerBound → ZMod q'}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Y)) (v : ℤ) :
    ∃ g : convexMeasureDef_312, convex_measure_eq_lem_1760 g X = mvpolyPolyDef_12 X (fun o => -v * core_arithmetic_iff_lem_206 Y o) ∧ convex_measure_eq_lem_1760 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := convex_measure_iff_lem_102.1 h
  obtain ⟨g, hg, h_step_hyp_6388⟩ := combinatorics_graph_eq_lem_4516 hX hXY fun y => Equiv.addRight (((-v * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₀))
  refine ⟨g, ?_, h_step_hyp_6388⟩
  rw [hg]
  funext o
  simp [mvpolyPolyDef_12, core_arithmetic_iff_lem_206]

end AnalyticZeroFree
