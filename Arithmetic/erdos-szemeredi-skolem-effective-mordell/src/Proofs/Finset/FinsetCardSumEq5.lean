module
public import Proofs.Derivation.DerivationMvpolyPoly29

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303
open Fintype (card)

private theorem card_sum_eq_of_finset_lem_6 {α δ : Type} [Fintype α] [DecidableEq α]
    (S : Finset δ) (good : δ → Finset α) :
    ∑ d ∈ S, (good d).card = ∑ a : α, (S.filter fun d => a ∈ good d).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem card_le_of_finset_lem_71 {α δ : Type} [Fintype α] [Nonempty α]
    [DecidableEq α] (S : Finset δ) (good : δ → Finset α)
    (h_step_52168 : ∀ d ∈ S, card α ≤ 2 * (good d).card) :
    ∃ a : α, S.card ≤ 2 * (S.filter fun d => a ∈ good d).card := by
  by_contra! h
  have aux_sym_8976 : S.card * card α ≤ 2 * ∑ d ∈ S, (good d).card := by
    rw [Finset.mul_sum]
    simpa using Finset.card_nsmul_le_sum S (fun d => 2 * (good d).card) (card α) h_step_52168
  have h_step_30432 : 2 * ∑ a : α, (S.filter fun d => a ∈ good d).card < card α * S.card := by
    rw [Finset.mul_sum]
    calc ∑ a : α, 2 * (S.filter fun d => a ∈ good d).card < ∑ _a : α, S.card :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => h a
      _ = card α * S.card := by simp [Finset.card_univ]
  rw [card_sum_eq_of_finset_lem_6] at aux_sym_8976
  rw [Nat.mul_comm] at aux_sym_8976
  exact absurd h_step_30432 (not_lt.mpr aux_sym_8976)

theorem aux_sym_4825 : finsetCardDef_85 := by
  intro α δ _ _ N
  induction N with
  | zero =>
    intro S good hS _
    refine ⟨∅, by simp, fun d hd => ?_⟩
    have : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    simp [this] at hd
  | succ N ih =>
    intro S good hS h_step_52168
    classical
    obtain ⟨a, ha⟩ := card_le_of_finset_lem_71 S good h_step_52168
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun d => a ∈ good d)
    have h_step_13181 : (S.filter fun d => a ∉ good d).card < 2 ^ N := by
      rw [pow_succ] at hS
      omega
    obtain ⟨𝓕, h_step_44623, h𝓕⟩ := ih _ good h_step_13181
      fun d hd => h_step_52168 d (Finset.filter_subset _ _ hd)
    refine ⟨insert a 𝓕, (Finset.card_insert_le a 𝓕).trans (by omega), fun d hd => ?_⟩
    by_cases aux_sym_5150 : a ∈ good d
    · exact ⟨a, Finset.mem_insert_self a 𝓕, aux_sym_5150⟩
    · obtain ⟨b, hb, aux_sym_7917⟩ := h𝓕 d (Finset.mem_filter.mpr ⟨hd, aux_sym_5150⟩)
      exact ⟨b, Finset.mem_insert_of_mem hb, aux_sym_7917⟩

end aux_sym_5167.V.AuxNs1303
