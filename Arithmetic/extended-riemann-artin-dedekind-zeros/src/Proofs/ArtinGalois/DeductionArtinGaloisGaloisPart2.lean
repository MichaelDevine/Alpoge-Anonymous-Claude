import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionIdealNe40
import Proofs.ArtinGalois.DeductionArtinGalois1020
import Proofs.ArtinGalois.DeductionArtinGaloisEq
import Proofs.ArtinGalois.DeductionArtinGaloisIffPart3
import Proofs.ArtinGalois.DeductionArtinGaloisIffPart2
import Proofs.ArtinGalois.DeductionArtinGaloisIffPart4
import Proofs.ArtinGalois.DeductionIdealCoprimeNe

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

theorem artin_galois_prop_of_galois_inj_lem
    (h : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
      [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ → IsIdealProdIffPred K M ψ) :
    InfPlaceGaloisIdealStruct := by
  intro K L _ _ _ _ _ _ ψ
  classical
  obtain ⟨m, hm, h_sum_eq_zero_hyp, h_mem_hyp_2074⟩ :=
    h K (ArtinGaloisNs86.artinGaloisDef_1020 ψ) (ArtinGaloisNs86.galoisDef_4 ψ) (ArtinGaloisNs86.inj_eq_lem_110 ψ)
  obtain ⟨c, abs_eq_lem_1044, h_step_hyp_41694, hc⟩ := ArtinGaloisNs86.ideal_coprime_ne_of_prod_lem (ArtinGaloisNs86.galoisDef_4 ψ) hm h_mem_hyp_2074
  refine ⟨c, ?_, ?_⟩
  · intro Q _ σ hσ
    have hpu : (Q.under (𝓞 (ArtinGaloisNs86.artinGaloisDef_1020 ψ))).under (𝓞 K) = Q.under (𝓞 K) :=
      Ideal.under_under (A := 𝓞 K) (B := 𝓞 (ArtinGaloisNs86.artinGaloisDef_1020 ψ)) Q
    have hp : (Q.under (𝓞 K)).IsMaximal := inferInstance
    have hp0 : Q.under (𝓞 K) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [hc]
    by_cases hI : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hI]
      have hbot := (ArtinGaloisNs86.artin_galois_iff_of_ideal_lem_8 ψ Q).1 hI
      have hnr : ¬ IsInfPlaceIdealIdealExistsPred K (ArtinGaloisNs86.artinGaloisDef_1020 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, ArtinGaloisNs86.artin_galois_iff_of_ideal_lem_4]
        exact not_not.2 hbot
      have hnle : ¬ m ≤ Q.under (𝓞 K) := fun hle => hnr ((h_sum_eq_zero_hyp _ hp).1 hle)
      have hcop : IsCoprime (Q.under (𝓞 K)) m := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra coeff_ne_zero_of_val_lem
        exact hnle (le_sup_right.trans (hp.eq_of_le coeff_ne_zero_of_val_lem le_sup_left).ge)
      rw [if_pos ⟨hp0, hcop⟩, artin_galois_eq_of_ideal_lem_70 _ hp hp0]
      have hfr := ArtinGaloisNs86.artin_galois_eq_of_ideal_lem_64 (K := K) (M := ArtinGaloisNs86.artinGaloisDef_1020 ψ) (ArtinGaloisNs86.galoisDef_4 ψ)
        (Q := Q.under (𝓞 (ArtinGaloisNs86.artinGaloisDef_1020 ψ)))
        (τ := AlgEquiv.restrictNormalHom (ArtinGaloisNs86.artinGaloisDef_1020 ψ) σ) (by rwa [hpu])
        (ArtinGaloisNs86.artin_galois_prop_of_ideal_lem_28 (ArtinGaloisNs86.artinGaloisDef_1020 ψ) hσ)
      rw [hpu] at hfr
      rw [hfr, ArtinGaloisNs86.artin_galois_eq_lem_6578]
    · rw [if_neg hI]
      have hr : IsInfPlaceIdealIdealExistsPred K (ArtinGaloisNs86.artinGaloisDef_1020 ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, ArtinGaloisNs86.artin_galois_iff_of_ideal_lem_4]
        exact fun hb => hI ((ArtinGaloisNs86.artin_galois_iff_of_ideal_lem_8 ψ Q).2 hb)
      have hle := (h_sum_eq_zero_hyp _ hp).2 hr
      rw [if_neg]
      rintro ⟨-, hcop⟩
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
      exact hp.ne_top hcop
  · intro v φ τ hφ hτ
    rw [h_step_hyp_41694]
    exact ArtinGaloisNs86.artin_galois_iff_of_inf_place_lem_4 ψ v φ τ hφ hτ

end ArtinGaloisNs1706

end Deduction
