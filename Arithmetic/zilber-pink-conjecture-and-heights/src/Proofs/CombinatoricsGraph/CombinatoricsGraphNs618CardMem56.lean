module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.CombinatoricsGraphNs562
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {Γ Δ : Type}

open Classical in
theorem card_mem_lem_56 [Fintype Γ] (A : Finset Γ) :
    (𝔼 x : Γ, if x ∈ A then (1 : ℝ) else 0) = A.card / Fintype.card Γ := by
  classical
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  simp

open Classical in
theorem card_mem_lem_14 [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (A : Finset Γ) :
    card_abs_prod_le_lem (fun o => E o ∈ A) = A.card / Fintype.card Γ := by
  rw [ConvexMeasureNs72.convex_measure_eq_lem_3454 hE]
  convert card_mem_lem_56 A

open Classical in
theorem combinatorics_graph_mem_lem_102 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (A : Set (Γ × Δ)) :
    (𝔼 c : Δ, card_abs_prod_le_lem fun o => (E o, c) ∈ A) = 𝔼 x : Γ × Δ, if x ∈ A then (1 : ℝ) else 0 := by
  have key : ∀ c : Δ, (card_abs_prod_le_lem fun o => (E o, c) ∈ A) = 𝔼 g : Γ, if (g, c) ∈ A then (1 : ℝ) else 0 := fun c => by
    convert ConvexMeasureNs72.convex_measure_eq_lem_3454 hE (fun g => (g, c) ∈ A)
  simp_rw [key]
  rw [Finset.expect_comm, ← Finset.univ_product_univ, Finset.expect_product]

open Classical in
theorem combinatorics_graph_ne_of_card_lem [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ]
    {V : towerBound → Γ × Δ} (hV : Loc V) {τ τ₀ : ℝ}
    (h_step_hyp_28838 : ∀ A : Finset (Γ × Δ), card_abs_prod_le_lem (fun o => V o ∈ A) ≤ A.card / Fintype.card (Γ × Δ) + τ)
    {Ê : towerBound → Γ} (h_step_hyp_59994 : MatrixLinearNs1134 Ê) (h₀ : card_abs_prod_le_lem (fun o => Ê o ≠ (V o).1) ≤ τ₀) :
    ∃ Z : towerBound → Δ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Ê Z) ∧ card_abs_prod_le_lem (fun o => Z o ≠ (V o).2) ≤ τ + τ₀ := by
  have hV2 : Loc fun o => (V o).2 := ConvexMeasureNs72.convex_measure_eq_lem_6678 hV hV (fun a _ => a.2)
  obtain ⟨Z, IsConvexMeasureExistsPred82, hi, coeff_ne_zero_of_val_lem⟩ := ConvexMeasureNs72.convex_measure_ne_lem_80 (Z := Ê) (V := fun o => (V o).2) h_step_hyp_59994.1 hV2
    (τ := τ + τ₀) (by
      intro A
      have h1 : card_abs_prod_le_lem (fun o => (Ê o, (V o).2) ∈ A) ≤ card_abs_prod_le_lem (fun o => V o ∈ A) +
          card_abs_prod_le_lem (fun o => (Ê o, (V o).2) ≠ V o) := ConvexMeasureNs72.convex_measure_ne_lem_24 (fun o => (Ê o, (V o).2)) V (· ∈ A)
      have h2 : (card_abs_prod_le_lem fun o => (Ê o, (V o).2) ≠ V o) = card_abs_prod_le_lem fun o => Ê o ≠ (V o).1 :=
        ConvexMeasureNs72.convex_measure_eq_zero_lem_322 fun o => by simp [Prod.ext_iff]
      have h3 : (card_abs_prod_le_lem fun o => V o ∈ A) ≤ A.toFinset.card / Fintype.card (Γ × Δ) + τ := by
        have := h_step_hyp_28838 A.toFinset
        simpa using this
      have h4 : (𝔼 c : Δ, card_abs_prod_le_lem fun o => (Ê o, c) ∈ A) = A.toFinset.card / Fintype.card (Γ × Δ) := by
        rw [combinatorics_graph_mem_lem_102 h_step_hyp_59994 A, ← card_mem_lem_56 A.toFinset]
        refine Finset.expect_congr rfl fun x _ => ?_
        simp [Set.mem_toFinset]
      linarith)
  exact ⟨Z, convex_measure_iff_lem_102.2 ⟨h_step_hyp_59994, IsConvexMeasureExistsPred82, hi.symm⟩, coeff_ne_zero_of_val_lem⟩

open Classical in
theorem card_le_lem_1074 {α : Type} [Fintype α] [Fintype Γ] {T : towerBound → α} (hT : MatrixLinearNs1134 T)
    (φ : α → Γ) {G : Set α} (hφ : Set.InjOn φ G) (hc : Fintype.card Γ ≤ Fintype.card α) (A : Finset Γ) :
    card_abs_prod_le_lem (fun o => φ (T o) ∈ A) ≤ A.card / Fintype.card Γ + card_abs_prod_le_lem (fun o => T o ∉ G) := by
  set S : Finset α := Finset.univ.filter fun a => φ a ∈ A ∧ a ∈ G with hS
  have h1 : card_abs_prod_le_lem (fun o => φ (T o) ∈ A) ≤ card_abs_prod_le_lem (fun o => T o ∈ S) + card_abs_prod_le_lem (fun o => T o ∉ G) :=
    ConvexMeasureNs72.convex_measure_le_lem_1206 fun o hB hC hA => hB (by simp [hS, hA, not_not.1 hC])
  have h2 : card_abs_prod_le_lem (fun o => T o ∈ S) = S.card / Fintype.card α := card_mem_lem_14 hT S
  have h3 : S.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ha ⊢
      exact ha.1
    · intro a ha b hb e
      simp only [hS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      exact hφ ha.2 hb.2 e
  have h4 : (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card Γ := by
    rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
    · have hA : A.card = 0 := by
        have := A.card_le_univ
        omega
      have hS0 : S.card = 0 := by omega
      simp [hS0, hA]
    · calc (S.card : ℝ) / Fintype.card α ≤ A.card / Fintype.card α :=
            div_le_div_of_nonneg_right (by exact_mod_cast h3) (by positivity)
        _ ≤ A.card / Fintype.card Γ :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h0) (by exact_mod_cast hc)
  linarith

end AnalyticZeroFree.CombinatoricsGraphNs562
