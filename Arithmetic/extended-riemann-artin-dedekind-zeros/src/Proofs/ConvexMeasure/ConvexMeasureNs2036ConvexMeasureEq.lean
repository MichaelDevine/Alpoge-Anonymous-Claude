module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs2036

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem convex_measure_eq_of_bij_lem_4 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d)
    {A : towerBound → Γ} {X : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, X o)) :
    MatrixLinearNs1134 fun o => (act (A o) (X o), X o) := by
  have hf : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
    rintro ⟨a, d⟩ ⟨a', d'⟩ hh
    simp only [Prod.mk.injEq] at hh ⊢
    obtain ⟨h1, rfl⟩ := hh
    exact ⟨(hb d).1 h1, rfl⟩
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.ofBijective _ hf)

theorem convex_measure_prop_lem_1688 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (card_prop_lem_8 θ ξ) (card_prop_lem_8 θ y) δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have h_step_hyp_42868 := convex_measure_eq_of_bij_lem_4 h.1 h_log_hyp_334
  have e1 := PolynomialRingsNs52.convex_measure_eq_lem_7584 θ ξ y A X h_log_hyp_334
  have e2 := PolynomialRingsNs52.convex_measure_eq_lem_7584 θ ξ y (fun o => act (A o) (X o)) X h_step_hyp_42868
  have core_arithmetic_le_lem_4728 := (ConvexMeasureNs1988.convex_measure_eq_lem_3878 ξ y _ h_log_hyp_334).convex_measure_eq_lem_7594 h_log_hyp_334.1
  have core_arithmetic_le_lem_2850 := (ConvexMeasureNs1988.convex_measure_eq_lem_3878 ξ y _ h_step_hyp_42868).convex_measure_eq_lem_7594 h_step_hyp_42868.1
  show dist (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (ξ.Y A) ⊞₂ core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X))
      (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (ξ.Y fun o => act (A o) (X o)) ⊞₂ core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (y.Y X)) ≤ δ
  rw [← e1, ← e2]
  exact (convex_measure_le_lem_2350 core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 θ).trans (h.2 A X h_log_hyp_334)

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs2036
