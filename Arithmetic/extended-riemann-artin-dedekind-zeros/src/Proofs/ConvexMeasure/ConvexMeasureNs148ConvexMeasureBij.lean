module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs148

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_prop_of_bij_lem_16 {Φ Γ Δ : Type} [Fintype Φ] [Fintype Γ] [Fintype Δ] [Nonempty Φ]
    {act : Φ × Γ → Δ → Φ × Γ} {h_step_hyp_41042 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_step_hyp_41042 a d) (hsnd : ∀ p d, (act p d).2 = h_step_hyp_41042 p.2 d)
    {y : ConvexMeasureNs1988 w (Φ × Γ)} {z : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act y z δ) : Le h_step_hyp_41042 (ConvexMeasureNs1988.proj y) z δ := by
  have h₁ := PolynomialRingsNs52.convex_measure_eq_lem_4032 h (Equiv.prodComm Γ Φ)
  have h₂ := PolynomialRingsNs52.convex_measure_prop_of_bij_lem_10 h₀ (fun p d => hsnd (p.2, p.1) d) h₁
  have hn : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.push (PolynomialRingsNs52.tensorLiouvilleDef_10 (Equiv.prodComm Γ Φ) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) y))
      (ConvexMeasureNs1988.proj y) 0 := by
    intro A _
    show dist (PolynomialRingsNs52.IsConvexMeasureExistsPred14 _ A) (ConvexMeasureNs1988.IsConvexMeasureExistsPred106 y A) ≤ 0
    unfold PolynomialRingsNs52.IsConvexMeasureExistsPred14
    split_ifs with hU
    · have hs : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 hU.choose A) := by
        simpa [mvpoly_poly_eq_lem_28] using
          PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodComm Γ Φ)) _ hU.choose_spec
      rw [ConvexMeasureNs1988.convex_measure_eq_lem_4424 y hU.choose A hs]
      have h_eq_hyp_9734 : (fun o => (Equiv.prodComm Γ Φ) (mvpoly_poly_eq_lem_28 A hU.choose o)) = mvpoly_poly_eq_lem_28 hU.choose A := by
        funext o
        simp [mvpoly_poly_eq_lem_28]
      show dist (absDef_484 A (y.Y fun o => (Equiv.prodComm Γ Φ) (mvpoly_poly_eq_lem_28 A hU.choose o))) _ ≤ 0
      rw [h_eq_hyp_9734, dist_self]
    · have hC : ¬ ∃ C : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C A) := by
        rintro ⟨C, hC⟩
        exact hU ⟨C, by simpa [mvpoly_poly_eq_lem_28] using
          PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (Equiv.prodComm Φ Γ)) _ hC⟩
      unfold ConvexMeasureNs1988.IsConvexMeasureExistsPred106
      rw [dif_neg hC]
      simp
  have h₃ := PolynomialRingsNs52.convex_measure_prop_lem_472 h₂ hn
  rwa [mul_zero, add_zero] at h₃

end ArtinDedekindLSeries.Filter.ConvexMeasureNs148
