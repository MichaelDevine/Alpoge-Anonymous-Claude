module

public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodLePred2Part2
import Proofs.ConvexMeasure.MatrixLinearNs1664ConvexMeasureLtPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
namespace ConvexMeasureNs34
variable [IsAlgClosed K] (hM : M.mass_2 = 1) {X G L P R T T' W : ConvexMeasureNs34 a}
include hM
theorem convex_measure_eq_lem_6932 (hL : L.ConvexMeasureNs1760) (h₁ : Le G L) (h₂ : Le L ((p : ℝ≥0) • G)) {C : ℝ≥0}
    (hT : Le T (C • L)) (hT' : Le T' (C • L)) (hc : ConvexMeasureNs92 T T') (h0 : convex_measure_eq_lem_828 T T' = 0)
    (hW : ConvexMeasureNs1172 (((p : ℝ≥0) + 1) • G) T' W)
    (hW' : ConvexMeasureNs1172 ((2 : ℝ≥0) • L) T W) (s) : G.star 1 (linear_recurrence_le_lem p s) = T.convex_measure_eq_lem_6218 s ⊞₂ T'.convex_measure_eq_lem_6218 s :=
  MatrixLinearNs1664.convex_measure_eq_lem_6932 hM hL h₁ h₂ hT hT' hc h0 hW hW' s
theorem convex_measure_prop_lem_988 (hR : R.ConvexMeasureNs1760) (hP : P.ConvexMeasureNs1760) (h : ConvexMeasureNs92 P R)
    (sat : ∀ s t : ℚ≥0, ∃ Y Q : ConvexMeasureNs34 a, ConvexMeasureNs1172 ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ ConvexMeasureNs2172 Y Q ∧
      ConvexMeasureNs92 P Q ∧ ConvexMeasureNs92 R Q)
    {θ : ℝ≥0} (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R :=
  MatrixLinearNs1664.convex_measure_prop_lem_988 hM hR hP h sat hθ hle
end ConvexMeasureNs34

end PlacedTensorLiouville.MatrixLinearNs370
