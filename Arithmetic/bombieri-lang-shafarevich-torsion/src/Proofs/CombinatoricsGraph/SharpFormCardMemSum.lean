module
public import Proofs.PolynomialRings.SharpFormPolyProdPoly

@[expose] public section

namespace Arithmetic2.V.SharpForm
open Fintype (card)

private theorem card_mem_of_sum_lem {α δ : Type} [Fintype α] [DecidableEq α]
    (S : Finset δ) (good : δ → Finset α) :
    ∑ d ∈ S, (good d).card = ∑ a : α, (S.filter fun d => a ∈ good d).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem card_le_lem_1132 {α δ : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (S : Finset δ) (good : δ → Finset α)
    (h_step_hyp_58940 : ∀ d ∈ S, card α ≤ 2 * (good d).card) :
    ∃ a : α, S.card ≤ 2 * (S.filter fun d => a ∈ good d).card := by
  by_contra! h
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : S.card * card α ≤ 2 * ∑ d ∈ S, (good d).card := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum S (fun d => 2 * (good d).card) (card α) h_step_hyp_58940
  have h_step_hyp_34514 : 2 * ∑ a : α, (S.filter fun d => a ∈ good d).card < card α * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a : α, 2 * (S.filter fun d => a ∈ good d).card < ∑ _a : α, S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = card α * S.card := by simp [Finset.card_univ]
  rw [card_mem_of_sum_lem] at polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [Nat.mul_comm] at polynomial_rings_le_of_mvpoly_poly_lem_152
  exact absurd h_step_hyp_34514 (not_lt.mpr polynomial_rings_le_of_mvpoly_poly_lem_152)

theorem abs_eq_lem_674 : CardStruct146 := by
  intro α δ _ _ N
  induction N with
  | zero =>
    intro S good hS _
    refine ⟨∅, by simp, fun d hd => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [this] at hd
  | succ N ih =>
    intro S good hS h_step_hyp_58940
    classical
    obtain ⟨a, ha⟩ := card_le_lem_1132 S good h_step_hyp_58940
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun d => a ∈ good d)
    have h_card_lt_hyp_2 : (S.filter fun d => a ∉ good d).card < 2 ^ N := by
      rw [pow_succ] at hS
      omega
    obtain ⟨𝓕, h_step_hyp_50424, h𝓕⟩ := ih _ good h_card_lt_hyp_2
      fun d hd => h_step_hyp_58940 d (Finset.filter_subset _ _ hd)
    refine ⟨insert a 𝓕, (Finset.card_insert_le a 𝓕).trans (by omega), fun d hd => ?_⟩
    by_cases matrix_det_le_of_cont_lem : a ∈ good d
    · exact ⟨a, Finset.mem_insert_self a 𝓕, matrix_det_le_of_cont_lem⟩
    · obtain ⟨b, hb, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := h𝓕 d (Finset.mem_filter.mpr ⟨hd, matrix_det_le_of_cont_lem⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, supp_coeff_le_of_mvpoly_poly_lem_80⟩

end Arithmetic2.V.SharpForm
