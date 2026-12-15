module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs1006ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2374ZmodLePred18
public import Proofs.CoreArithmetic.CoreArithmeticNs548CoreArithmeticLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1510

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

theorem convex_measure_eq_of_log_card_lem_16 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (v : Node2) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => IsZmodZmodEqPred2 Z (T γ)) (wittSubspaceDef_20 q' v ρ₀ Y) (convexMeasureDef_520 r v ρ₀ T) (ConvexMeasureNs1482.tendstoDef sc 5) := by
  have hR : CombinatoricsGraphNs1006.CombinatoricsGraphNs496 v T q q' (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)) :=
    ⟨Real.rpow_nonneg (le_trans (by positivity) mvpoly_poly_supp_mem_lem_114.1) _, CoreArithmeticNs2374.card_zmod_ne_zero_of_abs_lem mvpoly_poly_supp_mem_lem_114 v T hT hnm,
      CoreArithmeticNs2374.log_card_zmod_le_lem_4 mvpoly_poly_supp_mem_lem_114 v T hq hΓ⟩
  have h1 := CombinatoricsGraphNs1006.combinatorics_graph_prop_of_zmod_lem_26 (w := w) (q' := q') v ρ₀ Y T (fun i => IsConvexMeasureLePred98 v i) (fun _ x => x)
    (fun _ _ => rfl) hR
  have hN : MatrixLinearExpansionNs (add (MatrixLinearNs28.ConvexMeasureDefsNs.log_card_sum_le_lem (fun i => MatrixLinearNs28.ConvexMeasureDefsNs.IsAbsIffPred10 1 fun γ => IsConvexMeasureLePred98 v i (T γ)) r)
      (MatrixLinearNs28.ConvexMeasureDefsNs.IsAbsIffPred10 ρ₀ T)) (convexMeasureDef_520 (w := w) r v ρ₀ T) 0 := by
    have := CombinatoricsGraphNs1006.convex_measure_eq_lem_3854
      (MatrixLinearExpansionNs.add (CombinatoricsGraphNs1006.convex_measure_eq_lem_5956 (MatrixLinearNs28.ConvexMeasureDefsNs.convex_measure_prop_lem_1174 r v T))
        (CombinatoricsGraphNs1006.convex_measure_iff_lem_332 (y := MatrixLinearNs28.ConvexMeasureDefsNs.IsAbsIffPred10 ρ₀ T) fun _ _ => rfl))
      (CombinatoricsGraphNs1006.convex_measure_iff_lem_332 (y' := convexMeasureDef_520 (w := w) r v ρ₀ T) fun X _ => by
        simp only [add, ConvexMeasureNs1988.convexMeasureDef_800, MatrixLinearNs28.ConvexMeasureDefsNs.convex_measure_prop_lem_1630]
        rfl)
    simpa using this
  have h0 : ∀ γ, Function.Bijective fun Z : (∀ α, ZMod (q' α)) => IsZmodZmodEqPred2 Z (T γ) := fun γ => by
    rw [← Finite.injective_iff_bijective]
    intro Z₁ Z₂ h
    funext α
    have := congrFun h α
    simpa [IsZmodZmodEqPred2] using this
  have h3 := convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := fun Z γ => IsZmodZmodEqPred2 Z (T γ)) h0 (fun _ _ => rfl) (convex_measure_prop_lem_1752 h1 hN)
  refine polynomial_rings_prop_lem_1776 h3 ?_
  have := CoreArithmeticNs548.core_arithmetic_le_lem_4552 mvpoly_poly_supp_mem_lem_114 hρ
  linarith

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1510
