import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleLe

noncomputable section

namespace aux_sym_5167.AuxNs727.AuxNs266

open AuxNs6291 IntermediateField Module Set
open scoped NNReal Classical

theorem aux_lem_25820 : auxDef_5757 := by
  intro F M _ _ _ r I h A B hA hB
  obtain ⟨c, hc⟩ := h.low A hA
  refine ⟨c, fun n => ?_⟩
  have h0 : ∀ j : ℕ, (n + c) • aux_decl_224 id A - j • aux_decl_224 id B ≤ (n + c) • aux_decl_224 id A := fun j =>
    sub_le_self _ (nsmul_nonneg (le_of_finset_lem_35 id B) j)
  have h1 : ∀ j d : ℕ, AuxNs6677 F (aux_sym_10526 F ((n + c) • aux_decl_224 id A - j • aux_decl_224 id B)) d →
      AuxNs6677 F (aux_sym_10526 F ((n + c) • aux_decl_224 id A)) (d + j * (I (Fin.cons B fun _ => A) * (n + c + r).choose r)) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro d hd
      rw [succ_nsmul, ← sub_sub] at hd
      exact (ih _ (h.cut A B hA hB (n + c) _ d (h0 j) hd)).mono subset_rfl (le_of_eq (by ring))
  obtain ⟨d, h2, h3⟩ := ((h.upper A hA (n + c)).mono (aux_sym_10526.mono (h0 (n + c))) le_rfl).aux_sym_4080
  exact ⟨d, by rwa [smul_sub], h1 _ d h3 _ (hc n)⟩

end aux_sym_5167.AuxNs727.AuxNs266
