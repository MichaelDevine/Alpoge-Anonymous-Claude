import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionFinrankCardMem
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart5
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart11

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_card_le_of_ideal_lem (hcyc : IsCyclic Gal(M/K)) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) (hK : IsIdealIdealExistsPred12 K (· ∈ S))
    (h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K M p → p ∈ S) (k : Ideal (𝓞 K) → ℕ) :
    Module.finrank K M * (idealIdealDef_20 K M S k).relIndex (idealIdealDef_4 K S) ≤
      (∏ p ∈ S, Module.finrank K M / idealCardIdealDef K M p) * 2 ^ (IsInfPlaceIdealExistsPred K M).card := by
  obtain ⟨σ, hσ⟩ := hcyc.exists_generator
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  obtain ⟨hfin, hq⟩ := WittSubspaceNs36.finrank_card_mem_of_ideal_lem σ hσ S hS
  have h2 := WittSubspaceNs36.finrank_card_eq_of_ideal_lem σ hσ S hS hK h_sum_eq_zero_hyp
  have h3 := WittSubspaceNs36.finrank_card_le_of_ideal_lem_4 σ hσ S hS k hfin.1
  unfold CoreArithmeticNs1882.cardDef_8 at hq
  rw [h2, Nat.cast_one, div_one] at hq
  have hn' : (Module.finrank K M : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : Module.finrank K M * Nat.card (CoreArithmeticNs1882.CardStruct (WittSubspaceNs36.artinGaloisDef_1234 (WittSubspaceNs36.IsArtinGaloisMemPred34 K M σ)
      (WittSubspaceNs36.idealIdealDef_60 K M S) (WittSubspaceNs36.artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M)) =
      (∏ p ∈ S, Module.finrank K M / idealCardIdealDef K M p) * 2 ^ (IsInfPlaceIdealExistsPred K M).card := by
    have : ((Module.finrank K M : ℕ) : ℚ) * (Nat.card (CoreArithmeticNs1882.CardStruct (WittSubspaceNs36.artinGaloisDef_1234 (WittSubspaceNs36.IsArtinGaloisMemPred34 K M σ)
      (WittSubspaceNs36.idealIdealDef_60 K M S) (WittSubspaceNs36.artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M)) : ℚ) =
      ((∏ p ∈ S, Module.finrank K M / idealCardIdealDef K M p : ℕ) : ℚ) * 2 ^ (IsInfPlaceIdealExistsPred K M).card := by
      rw [hq]; field_simp
    exact_mod_cast this
  rw [← key]
  exact Nat.mul_le_mul_left _ h3

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
