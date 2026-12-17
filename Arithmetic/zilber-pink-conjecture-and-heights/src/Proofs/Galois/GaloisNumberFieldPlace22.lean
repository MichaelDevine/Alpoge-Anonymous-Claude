import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlaceEq25
import Proofs.Galois.GaloisIntermediateFieldNumberField50
import Proofs.Galois.GaloisIntermediateFieldNumberField43
import Proofs.Galois.GaloisNumberFieldPlaceIff2
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff6
import Proofs.Galois.GaloisNumberFieldPlaceIff5
import Proofs.Galois.GaloisNumberFieldPlaceNe3

namespace AuxNs288

namespace AuxNs3766

open NumberField NumberField.InfinitePlace

theorem of_galois_number_field_lem_4
    (h : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
      [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ → idealComplexProdDef K M ψ) :
    galoisNumberFieldPlaceDef := by
  intro K L _ _ _ _ _ _ ψ
  classical
  obtain ⟨m, hm, h_step_5122, h_step_26873⟩ :=
    h K (AuxNs428.intermediateFieldDef_47 ψ) (AuxNs428.galoisSubgroupComplexDef ψ) (AuxNs428.injective_of_complex_lem_2 ψ)
  obtain ⟨c, aux_sym_7610, h_step_36781, hc⟩ := AuxNs428.ideal_ne_of_complex_prod_lem (AuxNs428.galoisSubgroupComplexDef ψ) hm h_step_26873
  refine ⟨c, ?_, ?_⟩
  · intro Q _ σ hσ
    have hpu : (Q.under (𝓞 (AuxNs428.intermediateFieldDef_47 ψ))).under (𝓞 K) = Q.under (𝓞 K) :=
      Ideal.under_under (A := 𝓞 K) (B := 𝓞 (AuxNs428.intermediateFieldDef_47 ψ)) Q
    have hp : (Q.under (𝓞 K)).IsMaximal := inferInstance
    have hp0 : Q.under (𝓞 K) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [hc]
    by_cases hI : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hI]
      have hbot := (AuxNs428.iff_of_ideal_complex_lem_2 ψ Q).1 hI
      have hnr : ¬ idealDef_114 K (AuxNs428.intermediateFieldDef_47 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, AuxNs428.iff_of_ideal_lem_23]
        exact not_not.2 hbot
      have hnle : ¬ m ≤ Q.under (𝓞 K) := fun hle => hnr ((h_step_5122 _ hp).1 hle)
      have hcop : IsCoprime (Q.under (𝓞 K)) m := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra aux_sym_8036
        exact hnle (le_sup_right.trans (hp.eq_of_le aux_sym_8036 le_sup_left).ge)
      rw [if_pos ⟨hp0, hcop⟩, eq_of_ideal_complex_lem_6 _ hp hp0]
      have hfr := AuxNs428.eq_of_ideal_complex_lem_4 (K := K) (M := AuxNs428.intermediateFieldDef_47 ψ) (AuxNs428.galoisSubgroupComplexDef ψ)
        (Q := Q.under (𝓞 (AuxNs428.intermediateFieldDef_47 ψ)))
        (τ := AlgEquiv.restrictNormalHom (AuxNs428.intermediateFieldDef_47 ψ) σ) (by rwa [hpu])
        (AuxNs428.alg_hom_of_ideal_lem_6 (AuxNs428.intermediateFieldDef_47 ψ) hσ)
      rw [hpu] at hfr
      rw [hfr, AuxNs428.alg_hom_eq_of_complex_lem_4]
    · rw [if_neg hI]
      have hr : idealDef_114 K (AuxNs428.intermediateFieldDef_47 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, AuxNs428.iff_of_ideal_lem_23]
        exact fun hb => hI ((AuxNs428.iff_of_ideal_complex_lem_2 ψ Q).2 hb)
      have hle := (h_step_5122 _ hp).2 hr
      rw [if_neg]
      rintro ⟨-, hcop⟩
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
      exact hp.ne_top hcop
  · intro v φ τ hφ hτ
    rw [h_step_36781]
    exact AuxNs428.iff_of_place_ring_hom_lem_3 ψ v φ τ hφ hτ

end AuxNs3766

end AuxNs288
