module

public import Proofs.ConvexMeasure.MatrixLinearNs370MonoConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs460Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p]
  [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
theorem convex_measure_ne_zero_lem_190 [IsAlgClosed K] (hM : M.mass_2 = 1) (X : ConvexMeasureNs34 a) :
    Nonempty (ConvexMeasureNs1978 X) := by
  obtain ⟨O', d, X', matrix_linear_le_lem_378, ⟨B⟩⟩ := convex_measure_exists_lem_28 ⟨M, a, hM⟩ X
  obtain ⟨T, E, ⟨P⟩⟩ := ConvexMeasureNs860.convex_measure_exists_lem_362 ⟨⟨_, O', d⟩, X, X', matrix_linear_le_lem_378, B⟩
  exact (P.convex_measure_nonempty_lem_14 T.src.one).elim (ConvexMeasureNs1978.core_arithmetic_prop_lem_28 hM E.i X)
end PlacedTensorLiouville.MatrixLinearNs370
