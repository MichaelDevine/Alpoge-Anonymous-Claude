import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ZetaLSeries.DeductionLog58
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ZetaLSeries.DeductionLseriesNormLe
import Proofs.ZetaLSeries.DeductionSuppSubsetMvpoly
import Proofs.ZetaLSeries.DeductionDiff
import Proofs.ZetaLSeries.DeductionZetaLseriesEqPart3
import Proofs.ArtinGalois.DeductionArtinGaloisPrime
import Proofs.ArtinGalois.DeductionArtinGaloisNot
import Proofs.ZetaLSeries.DeductionLseriesCardEq
import Proofs.WittSubspace.DeductionWittSubspaceLt
import Proofs.WittSubspace.DeductionWittSubspaceEqPart10
import Proofs.ArtinGalois.DeductionProdMemDiscr

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

open scoped Classical in
theorem discr_finrank_abs_exists_lem (hFE : DedekindZetaDiscrDiffStruct) (h_eq_hyp_6606 : Statement2) (hhk : DiffNormStruct)
    (h_step_hyp_30152 : DiffExpNormStruct) (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a) :
    ∃ (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ) (a b : (Gal(L/K) →* ℂˣ) → ℕ),
      (∀ ψ ∈ card_sum_dvd_lem K L, Core.IsLseriesDiffExpExistsPred (F ψ) (artinGaloisDef_146 hr ψ).primeSpectrumIdealNormIdealDef
        (if ψ = 1 then 1 else 0) (a ψ) (b ψ) (if ψ = 1 then |(discr L : ℝ)| else 1)) ∧
      (∀ ψ, a ψ + b ψ = Module.finrank ℚ K) ∧
      Core.GaloisCardValStruct (fun s => ∏ ψ ∈ card_sum_dvd_lem K L, F ψ s) := by
  classical
  have hex : ∀ ψ : Gal(L/K) →* ℂˣ, ψ ≠ 1 → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = (artinGaloisDef_146 hr ψ).cardDef_4 s * (artinGaloisDef_146 hr ψ).lseriesCoeffDef s :=
    fun ψ hψ => witt_subspace_lt_of_diff_exp_lem hhk h_step_hyp_30152 _ (artin_galois_not_lem_44 hr hab hψ)
  let PolynomialRingsNs1186 : ℂ → ℂ := fun s =>
    ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2)
  let G : (Gal(L/K) →* ℂˣ) → ℂ → ℂ := fun ψ => if h : ψ = 1 then PolynomialRingsNs1186 else (hex ψ h).choose
  have val_fld_2938 : G 1 = PolynomialRingsNs1186 := by simp [G]
  have h_eq_hyp_9400 : ∀ ψ (h : ψ ≠ 1), G ψ = (hex ψ h).choose := fun ψ h => by simp [G, h]
  have mvpoly_poly_tot_deg_le_lem_206 : ∀ s, ∏ ψ ∈ card_sum_dvd_lem K L, G ψ s = ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE L s :=
    prod_mem_of_discr_diff_lem hFE hr hab G val_fld_2938 (fun ψ h => by
      rw [h_eq_hyp_9400 ψ h]; exact ⟨(hex ψ h).choose_spec.1, (hex ψ h).choose_spec.2.2⟩)
  have hrank : nrRealPlaces K + 2 * nrComplexPlaces K = Module.finrank ℚ K :=
    NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  have hcard : ∀ c : ZetaLSeriesNs6 K, c.inf_place_fld.card ≤ nrRealPlaces K := fun c =>
    (Finset.card_le_univ _).trans_eq rfl
  refine ⟨G, fun ψ => if ψ = 1 then nrRealPlaces K + nrComplexPlaces K else
      nrRealPlaces K - (artinGaloisDef_146 hr ψ).inf_place_fld.card + nrComplexPlaces K,
    fun ψ => if ψ = 1 then nrComplexPlaces K else
      (artinGaloisDef_146 hr ψ).inf_place_fld.card + nrComplexPlaces K, ?_, ?_, ?_⟩
  · intro ψ hψ
    by_cases h : ψ = 1
    · subst h
      simp only [ite_true]
      rw [val_fld_2938]
      have hc : (artinGaloisDef_146 hr (1 : Gal(L/K) →* ℂˣ)).primeSpectrumIdealNormIdealDef =
          fun n => (ZetaLSeriesNs2.primeSpectrumIdealNormIdealDef_6 K n : ℂ) := funext (artin_galois_prop_lem_792 hr)
      rw [hc]
      exact discr_abs_eq_lem_2 h_eq_hyp_6606 hFE h_step_hyp_30152 K L
    · simp only [h, ite_false]
      rw [h_eq_hyp_9400 ψ h]
      obtain ⟨hd, h_le_hyp_14824, heq⟩ := (hex ψ h).choose_spec
      refine ⟨hd, h_le_hyp_14824, ?_, le_refl 1, ?_, ?_⟩
      · intro s hs
        have h0 : ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE L s = 0 := by
          rw [← mvpoly_poly_tot_deg_le_lem_206 s]
          exact Finset.prod_eq_zero hψ (by rw [h_eq_hyp_9400 ψ h]; exact hs)
        exact ZetaLSeriesNs2.zeta_lseries_eq_lem_46 h_eq_hyp_6606 hFE L h0
      · intro n
        have h1 := ZetaLSeriesNs6.norm_le_lem_810 (artinGaloisDef_146 hr ψ) n
        have h2 := ZetaLSeriesNs2.finrank_le_lem_168 (K := K) n
        have hsum : nrRealPlaces K - (artinGaloisDef_146 hr ψ).inf_place_fld.card + nrComplexPlaces K +
            ((artinGaloisDef_146 hr ψ).inf_place_fld.card + nrComplexPlaces K) = Module.finrank ℚ K := by
          have := hcard (artinGaloisDef_146 hr ψ); omega
        rw [hsum]
        exact h1.trans h2
      · intro s hs
        have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
        have matrix_linear_eq_of_mvpoly_poly_lem_12 : (hex ψ h).choose =ᶠ[nhds s]
            fun z => (artinGaloisDef_146 hr ψ).cardDef_4 z * (artinGaloisDef_146 hr ψ).lseriesCoeffDef z :=
          Filter.eventually_of_mem (hopen.mem_nhds hs) (fun z hz => heq z hz)
        have hl : logDeriv (hex ψ h).choose s =
            logDeriv (fun z => (artinGaloisDef_146 hr ψ).cardDef_4 z * (artinGaloisDef_146 hr ψ).lseriesCoeffDef z) s := by
          simp only [logDeriv_apply, matrix_linear_eq_of_mvpoly_poly_lem_12.deriv_eq, matrix_linear_eq_of_mvpoly_poly_lem_12.eq_of_nhds]
        rw [hl]
        exact lseries_card_eq_lem (artinGaloisDef_146 hr ψ) hs
  · intro ψ
    by_cases h : ψ = 1
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false]
      have := hcard (artinGaloisDef_146 hr ψ); omega
  · intro s
    simp only [mvpoly_poly_tot_deg_le_lem_206]
    exact ZetaLSeriesNs2.zeta_lseries_prop_lem_8 hFE L s

end

end ArtinGaloisNs2122
end Deduction
