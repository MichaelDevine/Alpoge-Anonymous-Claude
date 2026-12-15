module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.MatrixLinear.CoreArithmeticNs1810Matrix138
public import Proofs.ConvexMeasure.AnalyticZeroFreeMvpolyPolySum
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart37

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs2586

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem log_abs_ne_zero_of_inj_lem : ∃ C : ℝ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (hasDerivDef_8 : Fin k → w.A.M.F) (R₀ : ℕ) (hz : ∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (hasDerivDef_8 v) R₀), (∀ v, w.A.ConvexMeasureReductionNs2 (hasDerivDef_8 v)) →
    1 ≤ k → 1 ≤ R₀ → ∀ H : ℕ, 1 ≤ H → (∀ v, |ν v| ≤ H) → (∀ v, ν v ≠ 0) →
    w.d.D ((injDef_72 hν hasDerivDef_8 R₀ hz).matrixLinearDef_38.convex_measure_eq_lem_120 ((0 : ℚ), (1 : ℚ))) ≤ ∑ v, w.d.D (hasDerivDef_8 v) +
      C * k ^ 2 * Real.log (2 * H) * ∑ v, norm_integral_eq_of_measurable_lem (hasDerivDef_8 v) ^ 2 + C * k * R₀ * Real.log (2 * k * R₀) := by
  obtain ⟨C, hC⟩ := ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs3950.log_inj_abs_le_lem
  refine ⟨C, fun w k ν hν hasDerivDef_8 R₀ hz hfin hk hR H hH h_step_hyp_12624 h_lt_hyp_468 => ?_⟩
  let E : MatrixLinearNs110.WittSubspaceNs624 w.A k := AnalyticZeroFree.matrixDetDef_88 (fun v => matrixDef_26 (ν v)) (fun v => det_inj_ne_zero_lem_2 (ν v))
    (convex_measure_ne_of_inj_lem hν) hasDerivDef_8 R₀ hz hfin (Finset.univ.sup fun v => matrixMatrixDef_2 (matrixDef_26 (ν v)))
    (fun v => Finset.le_sup (f := fun v => matrixMatrixDef_2 (matrixDef_26 (ν v))) (Finset.mem_univ v))
  have hoff : E.MatrixLinearNs2764 ((0 : ℚ), (1 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [convex_measure_eq_of_matrix_lem_70 E.toData2 (fun v => E.cast v)]
    simp [mvpolyPolySumDef_34, E, AnalyticZeroFree.matrixDetDef_88, matrixDef_26, h_lt_hyp_468 v]
  have key := hC w.A w.d k E (fun v => ((ν v : ℤ) : OnePoint ℤ)) H R₀ 0 hk
    (fun a b hab => hν (OnePoint.coe_injective hab)) hH
    (fun v c hc => by
      have := OnePoint.coe_injective hc
      subst this
      exact h_step_hyp_12624 v)
    (fun v => rfl) (fun v => rfl) hR (by simpa using hoff)
  have hE : injDef_72 hν hasDerivDef_8 R₀ hz = E.toData2 := rfl
  rw [hE, ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 E.toData2 hoff]
  simp only [Int.cast_zero, abs_zero, add_zero] at key
  exact key

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs2586
