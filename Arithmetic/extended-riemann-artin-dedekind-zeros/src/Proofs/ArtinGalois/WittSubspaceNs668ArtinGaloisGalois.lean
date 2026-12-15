import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseries
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionArtinGaloisPrime
import Proofs.ArtinGalois.DeductionArtinGaloisNot
import Proofs.ZetaLSeries.DeductionLseriesLog6
import Proofs.ZetaLSeries.WittSubspaceNs668DiffEq106

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem artin_galois_prop_of_galois_lem_16 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (hab : ∀ a b : Gal(L/K), a * b = b * a) (hr : InfPlaceGaloisIdealStruct)
    (hhk : DiffNormStruct) (ψ : Gal(L/K) →* ℂˣ) : IsZetaLseriesPropPred (ArtinGaloisNs2122.artinGaloisDef_146 hr ψ) L := by
  classical
  have matrix_linear_le_lem_796 : ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
      (ArtinGaloisNs2122.artinGaloisDef_146 hr (1 : Gal(L/K) →* ℂˣ)).toFun I = 1 := by
    intro I hI
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact absurd rfl hI
    | h₂ x hx =>
      rw [Ideal.isUnit_iff.mp hx]
      exact (ArtinGaloisNs2122.artinGaloisDef_146 hr (1 : Gal(L/K) →* ℂˣ)).map_top
    | h₃ a p ha hp ih =>
      have hp0 : p ≠ ⊥ := hp.ne_zero
      have hpp : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
      rw [(ArtinGaloisNs2122.artinGaloisDef_146 hr (1 : Gal(L/K) →* ℂˣ)).map_mul, ih ha]
      rw [mul_one]
      exact ArtinGaloisNs2122.artin_galois_prop_of_prime_spectrum_lem_8 (K := K) (L := L) hr ⟨p, hpp, hp0⟩
  have h_eq_hyp_3708 : (ArtinGaloisNs2122.artinGaloisDef_146 hr (1 : Gal(L/K) →* ℂˣ)).IdealSuppSchemeStruct :=
    fun I hI _ => matrix_linear_le_lem_796 I hI
  have hprinc : ∀ χ : Gal(L/K) →* ℂˣ, (ArtinGaloisNs2122.artinGaloisDef_146 hr χ).IdealSuppSchemeStruct ↔ χ = 1 := by
    intro χ
    constructor
    · intro h
      by_contra coeff_ne_zero_of_val_lem
      exact ArtinGaloisNs2122.artin_galois_not_lem_44 hr hab coeff_ne_zero_of_val_lem h
    · rintro rfl
      exact h_eq_hyp_3708
  have hmem : ∀ χ : Gal(L/K) →* ℂˣ, χ ∈ ArtinGaloisNs2122.card_sum_dvd_lem K L := by
    intro χ
    simp [ArtinGaloisNs2122.card_sum_dvd_lem]
  choose F h_diff_hyp_104 hF using fun χ : Gal(L/K) →* ℂˣ => complex_analytic_ne_zero_of_diff_lem hhk (ArtinGaloisNs2122.artinGaloisDef_146 hr χ)
  refine ⟨F ψ, fun _ => 1, fun s => ∏ χ ∈ (ArtinGaloisNs2122.card_sum_dvd_lem K L).erase ψ, F χ s, h_diff_hyp_104 ψ,
    differentiable_const 1, ?_, hF ψ, fun _ _ => one_ne_zero, ?_⟩
  · exact Differentiable.fun_finsetProd (fun χ _ => h_diff_hyp_104 χ)
  · intro s hs
    rw [one_mul, Finset.mul_prod_erase (ArtinGaloisNs2122.card_sum_dvd_lem K L) (fun χ => F χ s) (hmem ψ),
      Finset.prod_congr rfl (fun χ _ => hF χ s hs), Finset.prod_mul_distrib,
      ← ArtinGaloisNs2122.dedekind_zeta_prod_mem_lem hr hab hs]
    congr 1
    rw [Finset.prod_congr rfl (fun χ _ => if_congr (hprinc χ) rfl rfl)]
    rw [Finset.prod_ite_eq' (ArtinGaloisNs2122.card_sum_dvd_lem K L) 1 (fun _ => s - 1)]
    simp [hmem 1]

end

end Deduction.WittSubspaceNs668
