module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesAuxConvexMeasureNs1988
public import Proofs.ConvexMeasure.ConvexMeasureNs570CoprimeEqPrime
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1156.ConvexMeasureNs154

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

variable {w : CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_336 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • core_arithmetic_prop_lem_1546 s x = core_arithmetic_prop_lem_1546 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact CoreArithmeticNs3666.convex_measure_eq_zero_lem_2 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054, ih]

end ArtinDedekindLSeries.ConvexMeasureNs1156.ConvexMeasureNs154

namespace ArtinDedekindLSeries.ConvexMeasureNs1156

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries

variable {w : CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' CoreArithmeticNs3504 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]

theorem convex_measure_mem_of_zmod_lem_4 (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
    (hU : MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω))) (ρ : ℝ≥0) :
    ρ • w.zmodDef_34 ch X₁ E = core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
      if k.1 ∈ ch then ρ • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) else (0 : w.A.M.F) := by
  have h_step_hyp_26658 : CombinatoricsGraphNs454 (fun k : σ × Fin N => mvpoly_poly_eq_lem_28 (X₁ k) (E k)) :=
    (convex_measure_iff_lem_316 (E := fun k ω => (X₁ k ω, E k ω)).1 hU).2
  have hL : ∀ k, Loc (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) := h_step_hyp_26658.1
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) h_step_hyp_26658
    (x := fun k => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k))) fun k => ⟨convex_measure_eq_lem_3042 (hL k), convex_measure_eq_lem_6708 (hL k)⟩
  unfold CombinatoricsGraphNs232.zmodDef_34
  rw [ConvexMeasureNs154.convex_measure_eq_lem_336,
    ConvexMeasureNs570.convex_measure_eq_lem_3712 h_step_hyp_13302 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => h_step_hyp_13302.smul ρ _ (hmem k)]

end ArtinDedekindLSeries.ConvexMeasureNs1156
