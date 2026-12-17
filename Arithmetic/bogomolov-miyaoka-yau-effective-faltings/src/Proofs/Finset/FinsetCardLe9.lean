import Proofs.General.AuxDefs32

namespace aux_sym_5167.AuxNs99.AuxNs3699
open Finset
open scoped Classical

theorem aux_decl_356 {α β γ : Type} (S : Finset α) (A : Finset β) (p : α → γ) (q : β → γ)
    (hA : ∀ Q ∈ A, ∃ b ∈ S, p b = q Q) (hS : ∀ b ∈ S, (∃ b' ∈ S, b' ≠ b ∧ p b' = p b) ∨ ∃ Q ∈ A, q Q = p b)
    (h : S.card + A.card ≤ 2 * (S.image p).card) : Set.InjOn q A ∧ ∃ N ⊆ S, S.card ≤ N.card + A.card ∧
      (∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ p b' = p b) ∧ ∀ b ∈ N, ∀ Q ∈ A, q Q ≠ p b := by
  set M := S.filter fun b => ∃ Q ∈ A, q Q = p b with hM
  set N := S.filter fun b => ¬ ∃ Q ∈ A, q Q = p b with hN
  have pair : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ p b' = p b := fun b hb => by
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := mem_filter.1 hb
    obtain ⟨b', c1, c2, aux_sym_10146⟩ := (hS b aux_sym_8407).resolve_right aux_sym_6691
    exact ⟨b', mem_filter.2 ⟨c1, aux_sym_10146 ▸ aux_sym_6691⟩, c2, aux_sym_10146⟩
  have e1 : M.card + N.card = S.card := card_filter_add_card_filter_not _
  have e2 : M.image p = A.image q := by
    ext z
    simp only [mem_image, hM, mem_filter]
    refine ⟨fun ⟨b, ⟨_, Q, a, c⟩, d⟩ => ⟨Q, a, c.trans d⟩, fun ⟨Q, a, c⟩ => ?_⟩
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := hA Q a
    exact ⟨b, ⟨aux_sym_8407, Q, a, aux_sym_6691.symm⟩, aux_sym_6691.trans c⟩
  have aux_sym_7858 : (S.image p).card ≤ (M.image p).card + (N.image p).card := by
    refine le_trans (le_of_eq ?_) (card_union_le _ _)
    rw [← image_union, hM, hN, filter_union_filter_not_eq]
  have aux_sym_755 : 2 * (N.image p).card ≤ N.card := mul_card_image_le_card _ _ fun z hz => by
    obtain ⟨b, aux_sym_8407, rfl⟩ := mem_image.1 hz
    obtain ⟨b', c1, c2, aux_sym_10146⟩ := pair b aux_sym_8407
    exact one_lt_card.2 ⟨b', mem_filter.2 ⟨c1, aux_sym_10146⟩, b, mem_filter.2 ⟨aux_sym_8407, rfl⟩, c2⟩
  have aux_sym_6595 : (M.image p).card ≤ M.card := card_image_le
  have aux_sym_8197 : (A.image q).card ≤ A.card := card_image_le
  rw [e2] at aux_sym_7858 aux_sym_6595
  exact ⟨card_image_iff.1 (by omega), N, filter_subset _ _, by omega, pair,
    fun b hb Q a c => (mem_filter.1 hb).2 ⟨Q, a, c⟩⟩

theorem aux_sym_1717 {α Γ : Type} [LinearOrder Γ] (d : α → α → Γ) (T : Finset α) (hT : T.Nonempty) :
    ∃ (C : Finset α) (a : α → α), C ⊆ T ∧ C.card + 1 = T.card ∧ (∀ c ∈ C, a c ∈ T ∧ a c ≠ c) ∧
      (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → d c (a c) ≤ d c c' ∨ d c' (a c') ≤ d c' c) ∧
      ∀ D ⊆ C, D.Nonempty → ∃ c₀ ∈ D, a c₀ ∉ D ∧ ∀ c ∈ D, d c (a c) ≤ d c (a c₀) := by
  obtain ⟨_, -⟩ := exists_wellFoundedLT (α := α)
  have k : ∀ c, ∃ a, c ∈ T.erase (T.min' hT) → a ∈ T ∧ a < c ∧ ∀ t ∈ T, t < c → d c a ≤ d c t := fun c => by
    by_cases hc : c ∈ T.erase (T.min' hT)
    · obtain ⟨c1, c2⟩ := mem_erase.1 hc
      obtain ⟨a, a1, a2⟩ := exists_min_image (T.filter (· < c)) (d c)
        ⟨_, mem_filter.2 ⟨T.min'_mem hT, lt_of_le_of_ne (T.min'_le c c2) c1.symm⟩⟩
      exact ⟨a, fun _ => ⟨(mem_filter.1 a1).1, (mem_filter.1 a1).2, fun t t1 t2 => a2 t (mem_filter.2 ⟨t1, t2⟩)⟩⟩
    · exact ⟨c, fun e => (hc e).elim⟩
  choose a ha using k
  refine ⟨_, a, erase_subset (T.min' hT) T, card_erase_add_one (T.min'_mem hT),
    fun c hc => ⟨(ha c hc).1, (ha c hc).2.1.ne⟩, fun c hc c' hc' e => ?_, fun D hD n => ?_⟩
  · rcases lt_or_gt_of_ne e with l | l
    · exact .inr ((ha c' hc').2.2 c (mem_of_mem_erase hc) l)
    · exact .inl ((ha c hc).2.2 c' (mem_of_mem_erase hc') l)
  · have m := ha _ (hD (D.min'_mem n))
    exact ⟨_, D.min'_mem n, fun e => m.2.1.not_ge (D.min'_le _ e),
      fun c hc => (ha c (hD hc)).2.2 _ m.1 (m.2.1.trans_le (D.min'_le _ hc))⟩

end aux_sym_5167.AuxNs99.AuxNs3699
