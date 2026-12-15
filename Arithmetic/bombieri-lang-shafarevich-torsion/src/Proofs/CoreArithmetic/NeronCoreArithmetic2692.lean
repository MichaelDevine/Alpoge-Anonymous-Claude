module
public import Proofs.AbelianHeights.NeronSchemesCurvesNs466

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron
open NumberField

private lemma core_arithmetic_prop_lem_2692 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} {s t : Set K} (h : s ⊆ t)
    {ω : ⋀[K]^g Ω[K⁄L]} (hω : RegularOn L s ω) : RegularOn L t ω := by
  obtain ⟨n, a, f, hm, rfl⟩ := hω
  exact ⟨n, a, f, fun j => ⟨h (hm j).1, fun i => h ((hm j).2 i)⟩, rfl⟩

public theorem core_arithmetic_exists_lem_1308 : IsAbelianHeightsEqPred858 := by
  intro hN hP hL hR L R _ _ _ _ _ _ S _ A 𝒩 h_mem_hyp_2676 g hg ω
  ext c
  constructor
  · intro hc O hO h_step_hyp_18912
    obtain ⟨z, hz⟩ : ∃ z, 𝒩.localRing z ⊆ O := by
      rcases h_mem_hyp_2676 with h | h
      · exact hN L R S A 𝒩 h O hO h_step_hyp_18912
      · exact hP L R S A 𝒩 h { O.toSubring with mem_or_inv_mem' := hO.1 } h_step_hyp_18912
    exact core_arithmetic_prop_lem_2692 hz (hc z)
  · intro hc z
    obtain ⟨O, hO, h_mem_hyp_2126, h_step_hyp_18912⟩ := hL L R S A 𝒩 z
    have h := hR L A.SchemesCurvesStruct8 g O (algebraMap L A.SchemesCurvesStruct8 c • ω) hg hO
      fun O' h_eq_hyp_4800 hle => hc O' h_eq_hyp_4800 fun r => hle (h_step_hyp_18912 r)
    rw [← h_mem_hyp_2126] at h
    exact h

end Arithmetic2.AbelianHeights.Neron
