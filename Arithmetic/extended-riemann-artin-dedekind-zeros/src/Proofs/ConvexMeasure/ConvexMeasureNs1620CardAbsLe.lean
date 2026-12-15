module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2422
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1620

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

theorem card_abs_le_lem_90 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {st : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (u : ℤ) (V : towerBound → Box Q) (hV : MatrixLinearNs1134 V) :
    |norm_integral_eq_of_measurable_lem ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y V) ^ 2 - sumDef_196 sc.n st| ≤
      Fintype.card σ * (100 * sc.e * sc.T) := by
  set X : towerBound → Box Q := fun o => e.wittSubspaceDef_454 u (V o) with hX
  have h_det_hyp_82 : MatrixLinearNs1134 X := PolynomialRingsNs52.convex_measure_eq_lem_5558 (e.core_arithmetic_prop_lem_1088 u) V hV
  have hpi := convex_measure_iff_lem_316.mp (show MatrixLinearNs1134 fun ω α => (fun α ω => X ω α) α ω from h_det_hyp_82)
  have hc : ∀ α, ((J α).Y (fun o => X o α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun o => X o α) ((J α).Y (fun o => X o α)) :=
    fun α => ⟨(J α).mean _ (hpi.1 α), (J α).fix _ (hpi.1 α)⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hpi.2 hc hc
  have hY : (IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) u).Y V =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => (J α).Y (fun o => X o α) := rfl
  rw [hY, hn, sumDef_196, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ α, |norm_integral_eq_of_measurable_lem ((J α).Y (fun o => X o α)) ^ 2 - sumIntegralDef sc.n (st α) (st α)|
      ≤ ∑ _α : σ, 100 * sc.e * sc.T :=
        Finset.sum_le_sum fun α _ => (J α).abs_le_of_zmod_lem w (hpi.1 α)
    _ = Fintype.card σ * (100 * sc.e * sc.T) := by simp

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1620
