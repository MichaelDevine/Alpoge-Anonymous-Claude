import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceMem3
import Proofs.Galois.GaloisNumberFieldPlace28
import Proofs.Galois.GaloisNumberFieldPlaceEq33

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_card_le_of_ideal_lem (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : numberFieldIdealDef_4 K (· ∈ S))
    (h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (idealSubgroupFinsetDef_3 K M S k).relIndex (idealSubgroupFinsetDef K S) ≤
      (∏ p ∈ S, Module.finrank K M / idealCardDef K M p) * 2 ^ (placeAlgHomFinsetDef K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := AuxNs220.finrank_card_mem_of_ideal_lem σ hσ S hS
  have h2 := AuxNs220.finrank_card_eq_of_ideal_lem σ hσ S hS hK h_step_5122
  have h3 := AuxNs220.finrank_card_le_of_ideal_lem_3 σ hσ S hS k hfin.1
  unfold AuxNs3193.cardDef_7 at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (AuxNs3193.auxDef_6 (AuxNs220.subgroupDef_48 (AuxNs220.auxDef_8069 K M σ)
      (AuxNs220.idealSubgroupFinsetDef_5 K M S) (AuxNs220.mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / idealCardDef K M p) * 2 ^ (placeAlgHomFinsetDef K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (AuxNs3193.auxDef_6 (AuxNs220.subgroupDef_48 (AuxNs220.auxDef_8069 K M σ)
      (AuxNs220.idealSubgroupFinsetDef_5 K M S) (AuxNs220.mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / idealCardDef K M p : ℕ) : ℚ) * 2 ^ (placeAlgHomFinsetDef K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3

end AuxNs5869

end AuxNs3766

end AuxNs288
