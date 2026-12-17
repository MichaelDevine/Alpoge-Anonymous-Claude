import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module
open scoped NNReal Classical

private theorem aux_sym_290 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (cl : AuxNs2638)
    (P : aux_sym_9762 k F) : P.val 0 = 0 := (P.aux_iff_lem_8 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem aux_ne_zero_lem_585 {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    {P : aux_sym_9762 k F} {a : F} (h : P.aux_sym_61 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.aux_sym_210

private theorem aux_lem_184 {α : Type} (r : α → α → Prop) (Z : Finset α) (a₀ : α) (h₀ : a₀ ∈ Z) (refl : ∀ a ∈ Z, r a a)
    (symm : ∀ a a', r a a' → r a' a) :
    ∃ R ⊆ Z, a₀ ∈ R ∧ (∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a') ∧ ∀ a' ∈ Z, ∃ a ∈ R, r a a' := by
  obtain ⟨R, ⟨h1, h2, h3⟩, hmax⟩ := Set.exists_max_image
    {R : Finset α | R ⊆ Z ∧ a₀ ∈ R ∧ ∀ a ∈ R, ∀ a' ∈ R, r a a' → a = a'} Finset.card
    (Z.powerset.finite_toSet.subset fun R hR => by simpa using hR.1) ⟨{a₀}, by simp [h₀]⟩
  refine ⟨R, h1, h2, h3, fun a' ha' => ?_⟩
  by_contra h
  have hn : a' ∉ R := fun hh => h ⟨a', hh, refl _ ha'⟩
  have := hmax (insert a' R) ⟨Finset.insert_subset ha' h1, Finset.mem_insert_of_mem h2, fun x hx y hy hxy => by
    rcases Finset.mem_insert.1 hx with rfl | hx' <;> rcases Finset.mem_insert.1 hy with rfl | hy'
    · rfl
    · exact absurd ⟨y, hy', symm _ _ hxy⟩ h
    · exact absurd ⟨x, hx', hxy⟩ h
    · exact h3 x hx' y hy' hxy⟩
  rw [Finset.card_insert_of_notMem hn] at this
  omega

theorem aux_lem_13089 : auxDef_11352 := by
  intro cl hC hCe hD L Ω F _ _ _ _ _ _ b S V hb hV X B f β₀ hT hβ₀
  have AuxStruct76 := hC L Ω F b S V hb hV f hT.full
  have aux_sym_5619 : ∀ y : aux_sym_9762 Ω F, ∃ β, V.aux_sym_8954 f β ∧ (X.K y ≠ 0 → V.aux_sym_995 b f β y) := fun y => by
    by_cases h : X.K y = 0
    · exact ⟨β₀, hβ₀, fun h' => absurd h h'⟩
    · obtain ⟨h1, h2⟩ := hT.aux_sym_3679 y fun hy => hT.aux_sym_5212 y hy h
      obtain ⟨β, hβ⟩ := (hCe L Ω F b S V hb hV f hT.full).1 y h1 h2
      exact ⟨β, hβ.1, fun _ => hβ⟩
  choose c hc hc' using aux_sym_5619
  let W : Finset S.aux_sym_10325 := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.aux_sym_1352 γ ≠ 0 := fun γ => by simp [W, AuxNs5357.aux_sym_1352]
  have aux_sym_5944 : ∀ γ ∈ insert β₀ (X.K.support.image c ∪ W.filter (V.aux_sym_8954 f)), V.aux_sym_8954 f γ := fun γ hγ => by
    rcases Finset.mem_insert.1 hγ with rfl | hγ
    · exact hβ₀
    rcases Finset.mem_union.1 hγ with h | h
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 h
      exact hc y
    · exact (Finset.mem_filter.1 h).2
  obtain ⟨R, hR, h₀, hap, aux_sym_3246⟩ := aux_lem_184 (V.AuxNs6868 Ω f) _ β₀ (Finset.mem_insert_self _ _)
    (fun γ hγ => aux_lem_29850 V (aux_sym_5944 γ hγ)) fun _ _ => aux_lem_13780
  refine ⟨R, h₀, ⟨fun γ hγ => aux_sym_5944 γ (hR hγ), hap⟩, ?_, ?_⟩
  · unfold AuxStruct285.up
    rw [← cl.fld_1093 Ω F X, Finset.sum_congr rfl fun β _ => (sum_eq_of_finset_lem_29 (V.aux_sym_995 b f β) X.K X.K.support
      fun y _ h => Finsupp.mem_support_iff.2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨β, hβ, hg⟩ := aux_sym_3246 (c y) (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem c hy)))
    have h1 : V.aux_sym_995 b f β y := (AuxStruct76.aux_sym_9434 _ _ _ (hc' y (Finsupp.mem_support_iff.1 hy))).2 (aux_lem_13780 hg)
    rw [Finset.sum_eq_single_of_mem β hβ fun γ hγ aux_sym_8036 => if_neg fun h =>
      aux_sym_8036 (hap _ hγ _ hβ ((AuxStruct76.aux_sym_9434 _ _ _ h).1 h1)), if_pos h1]
  · have e : ∑ i, (2 * (aux_sym_2928 L (S.K i) : ℤ) - 2) = ∑ γ ∈ W, S.aux_sym_1352 γ := by
      rw [Finset.sum_sigma]
      exact Finset.sum_congr rfl fun i _ => (cl.fld_1093 L _ (S.X i)).symm
    unfold AuxStruct285.aux_decl_44
    rw [e, Finset.sum_congr rfl fun β _ => (sum_eq_of_finset_lem_29 (V.AuxNs6868 Ω f β) S.aux_sym_1352 W
      fun γ _ h => (hW γ).2 h).trans (Finset.sum_filter _ _), Finset.sum_comm]
    refine Finset.sum_le_sum fun γ hγ => ?_
    by_cases h : V.aux_sym_8954 f γ
    · obtain ⟨β, hβ, hg⟩ := aux_sym_3246 γ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h⟩)))
      rw [Finset.sum_eq_single_of_mem β hβ fun δ hδ aux_sym_8036 => if_neg fun h =>
        aux_sym_8036 (hap _ hδ _ hβ (aux_lem_8169 h (aux_lem_13780 hg))), if_pos hg]
    · rw [Finset.sum_eq_zero fun β _ => if_neg fun hg => h hg.2.1]
      exact (hD L _ (S.X γ.1) γ.2).2.1 (by_contra fun h' => h (hT.inf γ h'))

end aux_sym_5167.AuxNs6291.AuxNs6813
