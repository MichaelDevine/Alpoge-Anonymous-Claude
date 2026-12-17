import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Galois.GaloisNumberFieldPlaceEq34
import Proofs.Galois.GaloisNumberFieldPlaceLt
import Proofs.Galois.GaloisNumberFieldPlaceLt4
import Proofs.Galois.GaloisNumberFieldPlaceIff4

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem card_prod_le_of_ideal_lem_2 (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (k : Ideal (𝓞 K) → ℕ) :
    (∏ p ∈ S, auxDef_1900 K M p (k p)) * 2 ^ (placeAlgHomFinsetDef K M).card ≤ (idealSubgroupFinsetDef_3 K M S k).index := by
  classical
  set H : Option (Ideal (𝓞 K)) → Subgroup Kˣ :=
    fun i => Option.elim i (subgroupDef_42 K M) (fun p => idealSubgroupDef K p (k p) ⊔ subgroupNormDef K M) with hH
  set e : Ideal (𝓞 K) ↪ Option (Ideal (𝓞 K)) := ⟨some, Option.some_injective _⟩ with he
  set s : Finset (Option (Ideal (𝓞 K))) := insert none (S.map e) with hs
  have hnone : none ∉ S.map e := by simp [he]
  have hinf : (⨅ i ∈ s, H i) = idealSubgroupFinsetDef_3 K M S k := by
    ext x
    simp [hs, he, hH, idealSubgroupFinsetDef_3, Subgroup.mem_iInf, Subgroup.mem_inf]
  have hsurj : ∀ g : Option (Ideal (𝓞 K)) → Kˣ, ∃ x : Kˣ, ∀ i ∈ s, x * (g i)⁻¹ ∈ H i := by
    intro g
    obtain ⟨b, hb1, hb2⟩ := aux_lem_14989 S hS k (fun p => g (some p)) (fun _ => g none)
    refine ⟨b, ?_⟩
    intro i hi
    rcases i with _ | p
    · show b * (g none)⁻¹ ∈ subgroupDef_42 K M
      rw [aux_iff_lem_1741]
      intro v _
      have aux_sym_6589 := hb2 v
      have hbx : embedding_of_isReal v.2 (b : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero b)
      have hgx : embedding_of_isReal v.2 ((g none : Kˣ) : K) ≠ 0 :=
        (map_ne_zero _).mpr (Units.ne_zero _)
      rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, ← div_eq_mul_inv, div_pos_iff]
      rcases lt_or_gt_of_ne hgx with hg | hg
      · right
        refine ⟨?_, hg⟩
        rcases lt_or_gt_of_ne hbx with h | h
        · exact h
        · exact absurd (aux_sym_6589.mp h) (not_lt.mpr hg.le)
      · left
        exact ⟨aux_sym_6589.mpr hg, hg⟩
    · have hp : p ∈ S := by simpa [hs, he] using hi
      exact Subgroup.mem_sup_left (hb1 p hp)
  have hidx := i_inf_prod_eq_of_subgroup_lem s H hsurj
  rw [hinf, hs, Finset.prod_insert hnone, Finset.prod_map] at hidx
  rw [hidx]
  have h0 : (H none).index = 2 ^ (placeAlgHomFinsetDef K M).card := card_eq_lem_209
  rw [h0, mul_comm]
  apply le_of_eq
  congr 1

end AuxNs5869

end AuxNs3766

end AuxNs288
