module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart53
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.IndepFramesSurjective

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem core_arithmetic_exists_lem_244 {Z : towerBound → Γ} {E : towerBound → Δ} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hE : MatrixLinearNs1134 E) (h : IsConvexMeasureEqPred184 E Z) :
    ∃ (m : ℕ) (Y : towerBound → Fin m), Indep E Y ∧ IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 E Y) Z ∧ IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 E Y) := by
  classical
  have hs : Function.Surjective Z := MatrixLinearNs1134.surjective IsConvexMeasureExistsPred82
  set f : Γ → Δ := fun a => E (Function.surjInv hs a) with hf
  have h_step_hyp_48128 : ∀ ω, E ω = f (Z ω) := fun ω => h _ _ (Function.surjInv_eq hs (Z ω)).symm
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.2 ⟨Z (Classical.arbitrary towerBound)⟩
  have hΔ : 0 < Fintype.card Δ := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary towerBound)⟩
  have h_step_hyp_26934 : ∀ d, Fintype.card {a // f a = d} * Fintype.card Δ = Fintype.card Γ := by
    intro d
    have h1 : card_abs_prod_le_lem (fun ω => E ω = d) = 1 / Fintype.card Δ := hE.2 d
    have h_eq_hyp_9734 : (fun ω => E ω = d) = fun ω => f (Z ω) = d := funext fun ω => by rw [h_step_hyp_48128 ω]
    rw [h_eq_hyp_9734, convex_measure_eq_lem_1192 IsConvexMeasureExistsPred82 (fun a => f a = d), ComplexAnalyticNs196.card_abs_prod_le_lem] at h1
    rw [Fintype.card_subtype]
    have h_card_lt_hyp_18 : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hΓ
    have h_card_lt_hyp_30 : (0 : ℝ) < Fintype.card Δ := by exact_mod_cast hΔ
    rw [div_eq_div_iff h_card_lt_hyp_18.ne' h_card_lt_hyp_30.ne', one_mul] at h1
    exact_mod_cast h1
  set m := Fintype.card Γ / Fintype.card Δ
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left hΔ.ne' (h_step_hyp_26934 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : Γ ≃ Δ × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd Δ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  refine ⟨m, fun ω => (Φ (Z ω)).2, ?_, ?_, ?_⟩
  · have hp : mvpoly_poly_eq_lem_28 E (fun ω => (Φ (Z ω)).2) = fun ω => Φ (Z ω) := by
      funext ω
      exact Prod.ext (by rw [hΦ]; exact h_step_hyp_48128 ω) rfl
    have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E fun ω => (Φ (Z ω)).2) := by
      rw [hp]
      exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 IsConvexMeasureExistsPred82 Φ
    exact (convex_measure_iff_lem_102.1 hu).2.2
  · intro ω ω' hω
    have : E ω = E ω' := h _ _ hω
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
    exact ⟨this, by rw [hω]⟩
  · intro ω ω' hω
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at hω
    apply Φ.injective
    refine Prod.ext ?_ hω.2
    rw [hΦ, hΦ, ← h_step_hyp_48128, ← h_step_hyp_48128]
    exact hω.1

end AnalyticZeroFree.Cone
