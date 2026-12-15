import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.ArtinGalois.DeductionCardProdLe
import Proofs.ArtinGalois.DeductionArtinGaloisMemPart5

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem card_prod_le_of_ideal_lem (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K M p → m ≤ p)
    (hM : IsIdealIdealExistsPred12 M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ coreArithmeticDef_100 K m, localIndex K M p (sumDef_10 K m p)) * 2 ^ (IsInfPlaceIdealExistsPred K M).card ≤
      cardIdealDef_2 K M m *
        (idealIdealDef_20 K M (T ∪ coreArithmeticDef_100 K m) (sumDef_10 K m)).relIndex (idealIdealDef_4 K (T ∪ coreArithmeticDef_100 K m)) := by
  classical
  set S := T ∪ coreArithmeticDef_100 K m with h_step_hyp_43226
  set W := idealIdealDef_20 K M S (sumDef_10 K m) with hW
  set E := idealIdealDef_4 K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := card_prod_le_of_ideal_lem_2 (M := M) S hS (sumDef_10 K m)
  have h2 := artin_galois_le_of_ideal_lem_2 (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, localIndex K M p (sumDef_10 K m p)) * 2 ^ (IsInfPlaceIdealExistsPred K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * cardIdealDef_2 K M m := Nat.mul_le_mul_left _ h2
    _ = cardIdealDef_2 K M m * W.relIndex E := Nat.mul_comm _ _

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
