module

public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasure770
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_5004 {Γ₁ Γ₂ Θ : Type} [Fintype Γ₁] [Fintype Γ₂] [Fintype Θ] {act : Γ₂ → Θ → Γ₂}
    (L : ConvexMeasureNs1988 w Γ₁) {R : ConvexMeasureNs1988 w Γ₂} {y : ConvexMeasureNs1988 w Θ} {β : ℝ} (h : Le act R y β) :
    Le (fun p c => (p.1, act p.2 c)) (ConvexMeasureNs1988.box L R) y β := by
  have hb : ∀ c, Function.Bijective fun p : Γ₁ × Γ₂ => (p.1, act p.2 c) := fun c =>
    Function.Bijective.prodMap Function.bijective_id (h.1 c)
  have h0 : Le (fun p c => (p.1, act p.2 c)) (tensorLiouvilleDef_10 Prod.fst (matrix_linear_eq_lem_9628 (Φ := Γ₂)) L) (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Θ) 0 := by
    refine ⟨hb, fun A X _ => ?_⟩
    simp [tensorLiouvilleDef_10, ConvexMeasureNs1988.tensorLiouvilleDef_10, mvpoly_poly_eq_lem_20]
  have h1 : Le (fun p c => (p.1, act p.2 c)) (tensorLiouvilleDef_10 Prod.snd (matrix_linear_eq_lem_9380 (Φ := Γ₁)) R) y β := by
    refine ⟨hb, fun A X h_log_hyp_334 => ?_⟩
    have hu : MatrixLinearNs1134 fun o => ((A o).2, X o) :=
      convex_measure_eq_lem_5558 (matrix_linear_eq_lem_9380 (Φ := Γ₁)) _
        (convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodAssoc Γ₁ Γ₂ Θ)) _ h_log_hyp_334)
    exact h.2 (fun o => (A o).2) X hu
  have h2 := convex_measure_prop_lem_1752 (core_arithmetic_le_lem_86 h0 h1) (y' := y) (e := 0) (fun X _ => by simp [add, ConvexMeasureNs1988.convexMeasureDef_800, mvpoly_poly_eq_lem_20])
  exact polynomial_rings_prop_lem_1776 h2 (by simp)

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs986
