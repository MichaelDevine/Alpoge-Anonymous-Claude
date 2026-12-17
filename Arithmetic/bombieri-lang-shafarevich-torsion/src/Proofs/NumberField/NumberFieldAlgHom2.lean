module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886
open NumberField

private lemma aux_lem_22994 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {s t : Set K} (h : s ⊆ t)
    {ω : ⋀[K]^g Ω[K⁄L]} (hω : RegularOnInternal L s ω) : RegularOnInternal L t ω := by
  obtain ⟨n, a, f, hm, rfl⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (hm j).1, fun i => h ((hm j).2 i)⟩, rfl⟩

public theorem aux_lem_31523 : auxDef_10473 := by
  intro hN hP hL hR L R _ _ _ _ _ _ S _ A 𝒩 h_step_34408 g hg ω
  ext c
  constructor
  · intro hc O hO h_step_16706
    obtain ⟨z, hz⟩ : ∃ z, 𝒩.aux_sym_5398 z ⊆ O := by
      rcases h_step_34408 with h | h
      · exact hN L R S A 𝒩 h O hO h_step_16706
      · exact hP L R S A 𝒩 h { O.toSubring with mem_or_inv_mem' := hO.1 } h_step_16706
    exact aux_lem_22994 hz (hc z)
  · intro hc z
    obtain ⟨O, hO, h_step_27609, h_step_16706⟩ := hL L R S A 𝒩 z
    have h := hR L A.auxDef_212 g O (algebraMap L A.auxDef_212 c • ω) hg hO
      fun O' h_step_27837 hle => hc O' h_step_27837 fun r => hle (h_step_16706 r)
    rw [← h_step_27609] at h
    exact h

end aux_sym_5167.aux_sym_6953.AuxNs4886
