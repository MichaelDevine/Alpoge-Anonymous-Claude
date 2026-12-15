module
public import Proofs.ConvexMeasure.ConvexMeasureNs756ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
private theorem sum_eq_zero_lem_182 {Γ : Type} (c₀ : Γ) : H (fun _ : towerBound => c₀) = 0 := by
  unfold H
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  by_cases hc : c₀ = c
  · rw [convex_measure_eq_lem_1278 (fun _ => hc)]
    simp
  · rw [convex_measure_eq_zero_lem_50 (fun _ => hc)]
    simp

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 in
theorem sum_le_lem_1422 {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (Λ : ι → towerBound → Γ) (h : ∀ i, Loc (Λ i)) :
    H (fun o i => Λ i o) ≤ ∑ i, H (Λ i) := by
  classical
  have hF : Loc (fun o i => Λ i o) := Loc.coreArithmeticDef_34 h
  let M : Finset ι → towerBound → ι → Option Γ := fun s o i => if i ∈ s then some (Λ i o) else none
  have hM : ∀ s, Loc (M s) := fun s =>
    Loc.comp hF (fun x i => if i ∈ s then some (x i) else none)
  have key : ∀ s : Finset ι, H (M s) ≤ ∑ i ∈ s, H (Λ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : M ∅ = fun _ => fun _ => none := by
        funext o i; simp [M]
      rw [this, sum_eq_zero_lem_182]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (M (insert i s)) (mvpoly_poly_eq_lem_28 (M s) (Λ i)) := by
        intro ω ω' h_step_hyp_42948
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h_step_hyp_42948
        obtain ⟨h1, h2⟩ := h_step_hyp_42948
        funext j
        by_cases hj : j = i
        · subst hj; simp [M, h2]
        · have := congrFun h1 j
          simp [M, hj] at this ⊢
          split_ifs with hjs
          · simp [hjs] at this; rw [this]
          · rfl
      calc H (M (insert i s)) ≤ H (mvpoly_poly_eq_lem_28 (M s) (Λ i)) := log_card_sum_le_lem_82 (Loc.mvpoly_poly_eq_lem_28 (hM s) (h i)) h_eq_hyp_9734
        _ ≤ H (M s) + H (Λ i) := convex_measure_le_lem_106 (hM s) (h i)
        _ ≤ H (Λ i) + ∑ x ∈ s, H (Λ x) := by linarith
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun o i => Λ i o) (M Finset.univ) := by
    intro ω ω' h_step_hyp_42948
    funext i
    have := congrFun h_step_hyp_42948 i
    simpa [M] using this
  calc H (fun o i => Λ i o) ≤ H (M Finset.univ) := log_card_sum_le_lem_82 (hM _) h_eq_hyp_9734
    _ ≤ ∑ i, H (Λ i) := key _

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs1720.ConvexMeasureNs756
