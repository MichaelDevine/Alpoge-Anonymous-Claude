module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart4

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

open Classical

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_prop_of_log_lem_14 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {q : ℕ} [NeZero q] {p : ℕ → ℝ → ℝ≥0}
    (hq : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∃ (Q : ℕ) (_ : NeZero Q), (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (w.ConvexMeasureNs1206 sc Q p))
    (ζ : ZmodLogZmodStruct w sc q p) (J : w.ConvexMeasureNs1206 sc q p) :
    MatrixLinearExpansionNs ζ.toConvexMeasureNs1988 J.toArtinGaloisNs814.toConvexMeasureNs1988 (2 / sc.T) ∧ MatrixLinearExpansionNs J.toArtinGaloisNs814.toConvexMeasureNs1988 ζ.toConvexMeasureNs1988 (2 / sc.T) := by
  obtain ⟨Q, _, hQq, h_step_hyp_55370, ⟨h_le_hyp_11868⟩⟩ := hQ
  obtain ⟨h_step_hyp_33916, h_step_hyp_61318, -⟩ := ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 hT hq J
  have h1 := ConvexMeasureNs1482.convex_measure_prop_of_log_lem_74 hQq h_step_hyp_55370 h_le_hyp_11868 ζ h_step_hyp_33916
  rw [h_step_hyp_61318] at h1
  refine ⟨h1, fun X hX => ?_⟩
  rw [dist_comm]
  exact h1 X hX

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs436
