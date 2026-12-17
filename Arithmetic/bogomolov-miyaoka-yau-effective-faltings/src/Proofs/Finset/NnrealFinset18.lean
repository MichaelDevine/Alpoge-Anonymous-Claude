import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_20253 : auxDef_11367 := by
  intro K h_step_46992 hD h_step_2653 L Ω F _ _ _ _ _ _ t hB hg X b S M hM hS
  have conn := h_step_46992 L Ω F t hB hg X b S M hM
  have deg := K.degree L Ω F t hB X b S M hM.pre
  have d1 := (K.skel L S).1
  have all : ∀ s : Set S.ι, s.Nonempty → (∀ β ∈ S.aux_decl_114, β.1 ∈ s → (S.aux_sym_2786 β).1 ∈ s) → (∀ i ∈ s, S.d i ≤ 0) →
      False := by
    intro s h1 h2 h3
    have := conn s h1 fun β hβ => by
      by_cases h : β ∈ S.aux_decl_114
      · exact h2 β h hβ
      · rwa [S.aux_iff_lem_272.mp h]
    have := Finset.sum_nonpos (s := Finset.univ) fun i _ => h3 i (this ▸ Set.mem_univ i)
    omega
  have tail : ∀ i, S.d i = -1 → aux_sym_2928 L (S.K i) = 0 ∧ S.val i = 1 := fun i h => by
    have := d1 i
    omega
  have one : ∀ β ∈ S.aux_decl_114, ∀ γ ∈ S.aux_decl_114, γ.1 = β.1 → S.d β.1 = -1 → γ = β := fun β hβ γ hγ h h' =>
    Finset.card_le_one.mp (tail _ h').2.le _ (Finset.mem_filter.mpr ⟨hγ, h⟩) _ (Finset.mem_filter.mpr ⟨hβ, rfl⟩)
  obtain ⟨i, hi⟩ : ∃ i, S.d i = -1 := by
    obtain ⟨i, hi⟩ := not_forall.mp hS
    have h1 := d1 i
    have h2 : S.val i ≠ 0 := fun h => all {i} ⟨i, rfl⟩
      (fun β hβ h' => (Finset.notMem_empty β (Finset.card_eq_zero.mp h ▸ Finset.mem_filter.mpr ⟨hβ, h'⟩)).elim)
      (by
        rintro _ rfl
        omega)
    exact ⟨i, by omega⟩
  have hL : S.AuxStruct234 {i | S.d i = -1} := by
    refine ⟨fun i h => ⟨(tail i h).1, .inl (tail i h).2⟩, fun β hβ h1 h2 => ?_, fun β hβ h hf => (hf ?_).elim⟩
    · refine all {β.1, (S.aux_sym_2786 β).1} ⟨_, .inl rfl⟩ ?_ ?_
      · rintro γ hγ (h | h)
        · exact one β hβ γ hγ h h1 ▸ .inr rfl
        · rw [one _ (S.aux_sym_1375.mpr hβ) γ hγ h h2, S.aux_sym_5386]
          exact .inl rfl
      · rintro _ (rfl | rfl)
        exacts [h1.trans_le (by norm_num), h2.trans_le (by norm_num)]
    · unfold AuxNs5357.aux_sym_3399
      split_ifs with h'
      · obtain ⟨γ, g1, g2, aux_sym_8244⟩ := h'
        exact (g2 (S.aux_sym_9172 (one _ (S.aux_sym_1375.mpr hβ) _ (S.aux_sym_1375.mpr g1) aux_sym_8244 h))).elim
      · rfl
  obtain ⟨S', M', e, h', p1, p2, -⟩ := hD L Ω F t hB X b S M hM.pre _ hL
  refine ⟨S', M', h', ?_, fun j hj h i' => ?_⟩
  · have := (Set.ncard_pos (s := {i | S.d i = -1})).mpr ⟨i, hi⟩
    omega
  · obtain ⟨π, -, h1, -⟩ := h_step_2653 L Ω F t hB X b S M hM.pre j hj h
    obtain ⟨k, hk⟩ := (p1 (π (e.ι i'))).mp fun h => (p1 _).mpr ⟨i', rfl⟩ ((h1 _).1.symm.trans h)
    exact ⟨k, fun f => by rw [← e.v, ← e.v, hk, (h1 _).2]⟩

end aux_sym_5167.AuxNs6291.AuxNs2339
