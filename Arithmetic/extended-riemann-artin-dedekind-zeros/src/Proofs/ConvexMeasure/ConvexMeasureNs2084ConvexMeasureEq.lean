module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1006ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2374ZmodLePred18
import Proofs.ConvexMeasure.ConvexMeasureNs1084ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs548CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs2084

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_of_log_card_lem_2 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => IsZmodZmodEqPred2 Z (T γ)) (wittSubspaceDef_20 q' v ρ₀ Y) (convexMeasureDef_880 ((r : ℝ≥0) + ρ₀) T) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  have hR : CombinatoricsGraphNs1006.CombinatoricsGraphNs496 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) := by
    exact ⟨Real.rpow_nonneg (le_trans (by positivity) mvpoly_poly_supp_mem_lem_114.1) _, CoreArithmeticNs2374.card_zmod_ne_zero_of_abs_lem mvpoly_poly_supp_mem_lem_114 v T hT hnm,
      CoreArithmeticNs2374.log_card_zmod_le_lem_4 mvpoly_poly_supp_mem_lem_114 v T hq hΓ⟩
  have h_norm_lt_hyp_26 := CombinatoricsGraphNs1006.combinatorics_graph_prop_of_zmod_lem_26 (w := w) (q' := q') v ρ₀ Y T (h := fun _ x => x)
    (g := fun i => IsConvexMeasureLePred98 v i) (fun _ _ => rfl) hR
  have h_step_hyp_47996 := PolynomialRingsNs52.convex_measure_prop_lem_1752 h_norm_lt_hyp_26 (ConvexMeasureNs1084.convex_measure_eq_lem_5822 (w := w) T r ρ₀)
  have hbij : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => IsZmodZmodEqPred2 Z (T γ) := by
    intro γ
    refine ⟨fun Z Z' h => ?_, fun Z => ⟨IsZmodZmodEqPred2 Z (-T γ), ?_⟩⟩
    · funext α
      have := congrFun h α
      simpa [IsZmodZmodEqPred2] using this
    · funext α
      simp [IsZmodZmodEqPred2]
  have h_step_hyp_31246 := PolynomialRingsNs52.convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := fun Z γ => IsZmodZmodEqPred2 Z (T γ)) hbij (fun _ _ => rfl) h_step_hyp_47996
  have h_sum_hyp_8 := CoreArithmeticNs548.core_arithmetic_le_lem_4552 mvpoly_poly_supp_mem_lem_114 hρ
  exact PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h_step_hyp_31246 (by simpa using h_sum_hyp_8)

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs2084
