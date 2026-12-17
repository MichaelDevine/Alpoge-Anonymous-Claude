import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceLe5
import Proofs.Galois.GaloisNumberFieldPlaceMem8

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem card_prod_le_of_ideal_lem (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p)
    (h_step_5122 : ∀ p : Ideal (𝓞 K), p.IsMaximal → idealDef_114 K M p → m ≤ p)
    (hM : numberFieldIdealDef_4 M fun Q => Q.under (𝓞 K) ∈ T) :
    (∏ p ∈ T ∪ aux_decl_429 K m, auxDef_1900 K M p (aux_sym_199 K m p)) * 2 ^ (placeAlgHomFinsetDef K M).card ≤
      idealCardDef_2 K M m *
        (idealSubgroupFinsetDef_3 K M (T ∪ aux_decl_429 K m) (aux_sym_199 K m)).relIndex (idealSubgroupFinsetDef K (T ∪ aux_decl_429 K m)) := by
  classical
  set S := T ∪ aux_decl_429 K m with h_step_38171
  set W := idealSubgroupFinsetDef_3 K M S (aux_sym_199 K m) with hW
  set E := idealSubgroupFinsetDef K S with hE
  have hS : ∀ p ∈ S, p.IsMaximal := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact (hT p h).1
    · have hp' : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp h
      have hpr : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hp'
      have hpi : p.IsPrime := (Ideal.prime_iff_isPrime hpr.ne_zero).mp hpr
      exact hpi.isMaximal hpr.ne_zero
  have h1 := card_prod_le_of_ideal_lem_2 (M := M) S hS (aux_sym_199 K m)
  have h2 := le_of_ideal_finset_lem_4 (M := M) m hm T (fun p h => ⟨(hT p h).1, (hT p h).2⟩) hM
  have h3 : W.relIndex (W ⊔ E) * (W ⊔ E).index = W.index :=
    Subgroup.relIndex_mul_index le_sup_left
  have h4 : W.relIndex (W ⊔ E) = W.relIndex E := Subgroup.relIndex_sup_left E W
  rw [h4] at h3
  calc (∏ p ∈ S, auxDef_1900 K M p (aux_sym_199 K m p)) * 2 ^ (placeAlgHomFinsetDef K M).card ≤ W.index := h1
    _ = W.relIndex E * (W ⊔ E).index := h3.symm
    _ ≤ W.relIndex E * idealCardDef_2 K M m := Nat.mul_le_mul_left _ h2
    _ = idealCardDef_2 K M m * W.relIndex E := Nat.mul_comm _ _

end AuxNs5869

end AuxNs3766

end AuxNs288
