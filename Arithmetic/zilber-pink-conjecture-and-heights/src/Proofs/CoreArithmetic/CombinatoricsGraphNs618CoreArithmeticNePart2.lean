module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618CardMem56

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ : Type}

theorem core_arithmetic_ne_of_card_lem [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] [DecidableEq Γ] [DecidableEq Δ]
    {V : towerBound → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (h_step_hyp_28838 : ∀ A : Finset (Γ × Δ), card_abs_prod_le_lem (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : towerBound → Γ} (h_step_hyp_59994 : MatrixLinearNs1134 Ê) (h₀ : card_abs_prod_le_lem (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : towerBound → Δ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Ê Z) ∧ card_abs_prod_le_lem (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ :=
  CombinatoricsGraphNs562.combinatorics_graph_ne_of_card_lem hV h_step_hyp_28838 h_step_hyp_59994 h₀

theorem card_le_lem_504 {α : Type} [Fintype α] [Fintype Γ] [DecidableEq Γ] {T : towerBound → α} (hT : MatrixLinearNs1134 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    card_abs_prod_le_lem (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + card_abs_prod_le_lem (fun o => T o ∉ G) :=
  CombinatoricsGraphNs562.card_le_lem_1074 hT φ hφ hc A

end AnalyticZeroFree
