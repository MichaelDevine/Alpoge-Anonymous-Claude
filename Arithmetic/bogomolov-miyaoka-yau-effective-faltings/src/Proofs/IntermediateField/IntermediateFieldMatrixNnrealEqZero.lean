import Proofs.IntermediateField.IntermediateFieldMatrixNnreal7

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] [Fintype ι]
  [Fintype κ] {t : Ω} {s : ι → F} {s' : κ → F} {Φ : Finset F}

theorem aux_sym_3478 (hP : AuxNs1492) (hG : AuxNs1889) (ht : AuxNs311 L t) (hs : AuxNs295 Φ s) (Y : Finset (aux_sym_9762 Ω F)) :
    ∃ σ, aux_sym_8606 L t Φ s σ ∧ ∀ y ∈ Y, aux_sym_1389 Ω s σ y = 0 := by
  have := ht.aux_lem_595
  obtain ⟨Z, h0, aux_sym_5944⟩ := hG L Ω F t ht ι s hs.1 Φ Y hs
  obtain ⟨l, hl⟩ := hP L ι Z h0
  exact ⟨_, aux_sym_5944 l hl⟩

theorem Indep.le (k : AuxStruct41) (hA : auxDef_12124) (hN : aux_sym_183) (hM : AuxNs305) (ht : AuxNs311 L t) (hs : AuxNs295 Φ s)
    (hs' : AuxNs295 Φ s') {σ φ : F} (hσ : aux_sym_8606 L t Φ s σ) (h0 : φ ≠ 0) (hφ : φ ∈ aux_sym_2217 Ω (aux_sym_6598 Ω s'))
    (hd : ∀ x, aux_sym_1389 Ω s' φ x = 0 ∨ aux_sym_1389 Ω s σ x = 0) : aux_sym_373 L t s s' φ ≤ aux_sym_373 L t s' s σ := by
  choose c c1 c2 aux_sym_10146 using fun b => (((hA L Ω F t ht κ s' hs'.1 b).2 1).2 φ (by simpa using hφ)).1 h0
  have e := (hM L Ω F t ht ι s hs.1 Unit (fun _ => κ) (fun _ => s') (fun _ => 1) φ σ Φ (aux_sym_1389 Ω s' φ) c hs
    (fun _ => hs') hσ h0 (by simp [aux_sym_1389]) hd (fun b => ⟨c1 b, fun V hV a ha => ?_⟩)
    (by simpa only [c2] using (aux_lem_4155 k hN ht hs'.1 h0 hφ).1)).2
  · simpa [aux_sym_373, aux_sym_6081, c2] using e
  · obtain ⟨i, u, hu, e⟩ := aux_sym_10146 b V hV
    rw [e, inv_smul_smul₀ (c1 b)]
    simpa [mul_div_assoc] using mul_mem hu ((ha ()).2 i)

theorem aux_sym_9882 : auxDef_11919 := by
  intro k _ hA hN hM hP hG L Ω F _ _ _ _ _ _ t ht ι _ s _ κ _ s' Φ Φ' σ σ' h1 h2 h3 h4 hσ
  have key : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {s : ι → F} {s' : κ → F} {Φ Φ' σ σ'}, AuxNs295 Φ s → AuxNs295 Φ s' →
      AuxNs295 Φ' s → AuxNs295 Φ' s' → aux_sym_8606 L t Φ s σ → aux_sym_8606 L t Φ' s' σ' →
      (∀ y ∈ (aux_sym_1389 Ω s σ).support, aux_sym_1389 Ω s' σ' y = 0) → aux_sym_373 L t s' s σ = aux_sym_373 L t s s' σ' := by
    intro ι κ _ _ s s' Φ Φ' σ σ' h1 h2 h3 h4 hσ hσ' hd
    have hd' : ∀ x, aux_sym_1389 Ω s' σ' x = 0 ∨ aux_sym_1389 Ω s σ x = 0 := fun x =>
      or_iff_not_imp_right.2 fun h => hd x (Finsupp.mem_support_iff.2 h)
    exact le_antisymm (Indep.le k hA hN hM ht h4 h3 hσ' hσ.1 hσ.2.1 fun x => (hd' x).symm)
      (Indep.le k hA hN hM ht h1 h2 hσ hσ'.1 hσ'.2.1 hd')
  have two : ∀ σ', aux_sym_8606 L t Φ' s σ' → aux_sym_373 L t s' s σ = aux_sym_373 L t s' s σ' := fun σ' hσ' => by
    obtain ⟨τ, hτ, hz⟩ := aux_sym_3478 hP hG ht h2 ((aux_sym_1389 Ω s σ).support ∪ (aux_sym_1389 Ω s σ').support)
    exact (key h1 h2 h1 h2 hσ hτ fun y hy => hz y (Finset.mem_union_left _ hy)).trans
      (key h3 h4 h1 h2 hσ' hτ fun y hy => hz y (Finset.mem_union_right _ hy)).symm
  refine ⟨fun hσ' => ?_, two σ'⟩
  obtain ⟨τ, hτ, hz⟩ := aux_sym_3478 hP hG ht h3 (aux_sym_1389 Ω s' σ').support
  exact (two τ hτ).trans (key h4 h3 h4 h3 hσ' hτ hz).symm

end aux_sym_5167.AuxNs6225.Inter
