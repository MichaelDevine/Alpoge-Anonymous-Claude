module

public import Proofs.PolynomialRings.MatrixLinearNs370CombinatoricsGraphNs4Part2
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearLePart2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026
variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K} {p : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

theorem Plane.combinatorics_graph_eq_of_zmod_lem_98 (P : Plane p M) (j : OnePoint (ZMod p)) :
    ConvexMeasureNs836 (P.H j) ((p + 1) * P.c.R) :=
  MatrixLinearNs2276.combinatorics_graph_eq_of_zmod_lem_98 P j
theorem Plane.sum_le_lem_766 (P : Plane p M) : ConvexMeasureNs836 P.ConvexMeasureNs86 ((p ^ 2 + 3 * p + 1) * P.c.R) := by
  rw [show (p ^ 2 + 3 * p + 1) * P.c.R = (p + 1) * ((p + 1) * P.c.R) + p * P.c.R by ring]
  exact (MatrixLinearNs2276.convex_measure_eq_lem_882 P).box (P.c.convex_measure_eq_lem_2568.smul p)
theorem Plane.sum_le_lem_1232 (P : Plane p M) (n : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (P.E (n + 1)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (P.E n) +
    ∑ i ∈ Finset.range (n + 2), ConvexMeasureNs826.matrixLinearDef_900 (P.ConvexMeasureNs86.step ((p ^ 2 + p + 1) * P.c.R - i)) :=
  (MatrixLinearNs2276.sum_le_lem_416 P (n + 1)).trans (add_le_add (MatrixLinearNs2276.combinatorics_graph_le_lem_698 P) le_rfl)
theorem Plane.IsAbsPropPred (P : Plane p M) : ∀ᶠ n : ℕ in atTop, ConvexMeasureNs826.matrixLinearDef_900 (P.E n) ≤
    ((n + 2).choose 2 : ℕ) * M.mass_2 - (n + 1) * polynomialRingsDef_558 P.ConvexMeasureNs86 ((p ^ 2 + p + 1) * P.c.R) +
      matrixPrimeZmodDef P.ConvexMeasureNs86 ((p ^ 2 + p + 1) * P.c.R) := by
  refine eventually_atTop.2 ⟨_, fun n hn => le_trans ?_
    (ConvexMeasureNs2026.MatrixLinearNs2276.sum_le_lem_518 P.sum_le_lem_766 (s := 2 * p * P.c.R) ?_ hn)⟩
  · clear hn
    induction n with
    | zero => simpa [MatrixLinearNs2276.abs_lt_lem_112, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] using MatrixLinearNs2276.sum_le_lem_416 P 0
    | succ n ih =>
      rw [Finset.sum_range_succ _ (n + 1)]
      exact (P.sum_le_lem_1232 n).trans (add_le_add ih le_rfl)
  · push_cast
    ring
end PlacedTensorLiouville.MatrixLinearNs370
