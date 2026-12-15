module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart41
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Smul
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3154
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

def absDef_78 {κ : Type} {Γ Θ : κ → Type} (E : ∀ α, towerBound → Γ α) (V : ∀ α, towerBound → Θ α) :
    ∀ j : κ ⊕ κ, towerBound → Sum.elim Γ Θ j
  | .inl α => E α
  | .inr α => V α

theorem core_arithmetic_prop_lem_3654 {Γ₁ : Type} {W₁ : towerBound → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, towerBound → Θ α} (hV : MatrixLinearNs1134 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Γ : κ → Type} {E : ∀ α, towerBound → Γ α} (hE : ∀ α, IsConvexMeasureEqPred184 (E α) W₁)
    (h_lt_hyp_2190 : CombinatoricsGraphNs454 E) : CombinatoricsGraphNs454 (absDef_78 E V) := by
  obtain ⟨h_le_hyp_6386, -⟩ := convex_measure_iff_lem_316.mp hV
  have h_step_hyp_38376 : Indep (fun o α => V α o) (fun o α => E α o) :=
    hVW.mono (fun _ _ h => h) (fun ω ω' h => funext fun α => hE α ω ω' h)
  refine ⟨fun j => ?_, fun c => ?_⟩
  · cases j with
    | inl α => exact h_lt_hyp_2190.1 α
    | inr α => exact (h_le_hyp_6386 α).1
  · have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun ω => ∀ j, absDef_78 E V j ω = c j) = fun ω =>
        (fun α => V α ω) = (fun α => c (.inr α)) ∧ (fun α => E α ω) = (fun α => c (.inl α)) := by
      funext ω
      apply propext
      constructor
      · intro h
        exact ⟨funext fun α => h (.inr α), funext fun α => h (.inl α)⟩
      · rintro ⟨h1, h2⟩ j
        cases j with
        | inl α => exact congrFun h2 α
        | inr α => exact congrFun h1 α
    have h_eq_hyp_6414 : card_abs_prod_le_lem (fun ω => (fun α => E α ω) = (fun α => c (.inl α))) =
        ∏ α, card_abs_prod_le_lem (fun ω => E α ω = c (.inl α)) := by
      rw [← h_lt_hyp_2190.2 (fun α => c (.inl α))]
      congr 1
      funext ω
      exact propext funext_iff
    have h_step_hyp_34172 : card_abs_prod_le_lem (fun ω => (fun α => V α ω) = (fun α => c (.inr α))) =
        ∏ α, card_abs_prod_le_lem (fun ω => V α ω = c (.inr α)) := by
      have matrix_linear_le_lem_796 : ∀ α, card_abs_prod_le_lem (fun ω => V α ω = c (.inr α)) = 1 / Fintype.card (Θ α) :=
        fun α => (h_le_hyp_6386 α).2 (c (.inr α))
      rw [hV.2 (fun α => c (.inr α)), Finset.prod_congr rfl fun α _ => matrix_linear_le_lem_796 α, Fintype.card_pi]
      simp only [one_div, Nat.cast_prod, Finset.prod_inv_distrib]
    show card_abs_prod_le_lem (fun ω => ∀ j, absDef_78 E V j ω = c j) = ∏ j, card_abs_prod_le_lem (fun ω => absDef_78 E V j ω = c j)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h_step_hyp_38376.2.2 (fun α => c (.inr α)) (fun α => c (.inl α)), Fintype.prod_sum_type, h_step_hyp_34172, h_eq_hyp_6414, mul_comm]
    rfl

end AnalyticZeroFree.Field.Quantitative.CoreArithmeticNs3154
