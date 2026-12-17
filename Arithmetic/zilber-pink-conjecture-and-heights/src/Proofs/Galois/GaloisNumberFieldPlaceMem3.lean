import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.General.CardEq5
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.Galois.GaloisNumberFieldPlaceIff7
import Proofs.Galois.GaloisNumberFieldPlaceEq28
import Proofs.Galois.GaloisNumberFieldPlaceNe

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_card_mem_of_ideal_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    auxDef_12612 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M) ∧
      cardDef_7 (subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / idealCardDef K M p : ℕ) : ℚ) * 2 ^ (placeAlgHomFinsetDef K M).card /
          Module.finrank K M := by
  classical
  have h_step_11397 : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hle := le_of_ideal_finset_lem (K := K) (M := M) S
  set σA := subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ) with h_step_27709
  set h_step_47585 := subgroupDef_48 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (mem_of_ideal_finset_lem_8 S σ) with h_step_31218
  set h_step_37554 := subgroupDef_55 (auxDef_8069 K M σ) (idealSubgroupFinsetDef_5 K M S) (algHomSubgroupDef_4 M) (mem_of_ideal_finset_lem_8 S σ)
    (aux_mem_lem_2122 σ) with h_step_55888
  let f : Additive (algHomSubgroupDef_4 M) →+ Additive (idealSubgroupFinsetDef_5 K M S) :=
    MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive (idealSubgroupFinsetDef_5 K M S) →+
      Additive (idealSubgroupFinsetDef_5 K M S ⧸ (algHomSubgroupDef_4 M).subgroupOf (idealSubgroupFinsetDef_5 K M S)) :=
    MonoidHom.toAdditive (QuotientGroup.mk' _)
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  have hfg : Function.Exact f g := by
    intro y
    change QuotientGroup.mk' _ (Additive.toMul y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (Additive.toMul a).2
  have hfσ : ∀ a, f (σA a) = h_step_47585 (f a) := fun a => rfl
  have h_step_27942 : ∀ b, g (h_step_47585 b) = h_step_37554 (g b) := fun b => rfl
  have h_step_25556 : ∀ (k : ℕ) (b : Additive (idealSubgroupFinsetDef_5 K M S)),
      ((Additive.toMul ((⇑h_step_47585)^[k] b) : idealSubgroupFinsetDef_5 K M S) : Mˣ) =
        auxDef_8069 K M (σ ^ k) (Additive.toMul b : idealSubgroupFinsetDef_5 K M S) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change auxDef_8069 K M σ ((Additive.toMul ((⇑h_step_47585)^[k] b) : idealSubgroupFinsetDef_5 K M S) : Mˣ) = _
      rw [ih]
      rfl
  have hB : h_step_47585 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑h_step_47585)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [h_step_25556, h_step_11397]
    rfl
  have hA : σA ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[Module.finrank K M] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (Module.finrank K M)) a]
    change (h_step_47585 ^ Module.finrank K M) (f a) = f a
    rw [hB]
    rfl
  have hC : h_step_37554 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑h_step_37554)^[Module.finrank K M] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) h_step_27942 (Module.finrank K M)) b]
    change g ((h_step_47585 ^ Module.finrank K M) b) = g b
    rw [hB]
    rfl
  obtain ⟨h_step_275, h_step_37499⟩ := finrank_card_eq_of_subgroup_lem σ hσ
  obtain ⟨hCf, h_step_4739⟩ := finrank_prod_mem_of_ideal_lem σ hσ S hS
  obtain ⟨hBf, h_step_22959⟩ :=
    (aux_eq_lem_7582 σA h_step_47585 h_step_37554 (Module.finrank K M) f g hf hg hfg hfσ h_step_27942 hA hB hC).1 h_step_275 hCf
  refine ⟨hBf, h_step_22959.trans ?_⟩
  rw [show cardDef_7 σA (Module.finrank K M) = _ from h_step_37499,
    show cardDef_7 h_step_37554 (Module.finrank K M) = _ from h_step_4739]
  ring

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
