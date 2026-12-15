import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart2
import Proofs.ArtinGalois.DeductionArtinGalois146
import Proofs.ArtinGalois.DeductionArtinGaloisPrime
import Proofs.ArtinGalois.DeductionArtinGaloisExists
import Proofs.ZetaLSeries.DeductionLseriesLog6
import Proofs.ArtinGalois.DeductionCardEq198

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem prod_mem_of_discr_diff_lem (hFE : DedekindZetaDiscrDiffStruct) (hr : InfPlaceGaloisIdealStruct) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (F : (Gal(L/K) →* ℂˣ) → ℂ → ℂ)
    (val_fld_1424 : F 1 = fun s =>
      ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
    (hF : ∀ ψ, ψ ≠ 1 → Differentiable ℂ (F ψ) ∧
      ∀ s : ℂ, 1 < s.re → F ψ s = (artinGaloisDef_146 hr ψ).cardDef_4 s * (artinGaloisDef_146 hr ψ).lseriesCoeffDef s)
    (s : ℂ) : ∏ ψ ∈ card_sum_dvd_lem K L, F ψ s = ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE L s := by
  classical
  have hK0 : |(discr K : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero K)
  have h_le_hyp_4022 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast discr_ne_zero L)
  have deriv_coeff_nat_deg_le_lem_6 : ∀ z : ℂ, ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
      (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (z / 2) =
      ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) := by
    intro z
    rw [← Complex.mul_cpow_ofReal_nonneg (abs_nonneg _)
      (div_nonneg (abs_nonneg _) (abs_nonneg _)), ← Complex.ofReal_mul, mul_div_cancel₀ _ hK0]
  have key : ∀ z : ℂ, 1 < z.re → ∏ ψ ∈ card_sum_dvd_lem K L, F ψ z = ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE L z := by
    intro z hz
    have h1 : (1 : Gal(L/K) →* ℂˣ) ∈ card_sum_dvd_lem K L := by simp [card_sum_dvd_lem]
    have h_prod_mem_hyp_4 : ∏ ψ ∈ (card_sum_dvd_lem K L).erase 1, F ψ z = ∏ ψ ∈ (card_sum_dvd_lem K L).erase 1,
        (artinGaloisDef_146 hr ψ).cardDef_4 z * (artinGaloisDef_146 hr ψ).lseriesCoeffDef z :=
      Finset.prod_congr rfl (fun ψ hψ => (hF ψ (Finset.ne_of_mem_erase hψ)).2 z hz)
    have matrix_linear_le_lem_796 : F 1 z = z * (z - 1) * ((|(discr L : ℝ)| : ℝ) : ℂ) ^ (z / 2) *
        ((artinGaloisDef_146 (K := K) (L := L) hr 1).cardDef_4 z *
          (artinGaloisDef_146 (K := K) (L := L) hr 1).lseriesCoeffDef z) := by
      rw [val_fld_1424]
      simp only
      rw [ZetaLSeriesNs2.dedekind_zeta_discr_abs_eq_lem hFE K hz, artin_galois_prop_lem_830 hr hz, ZetaLSeriesNs6.cardDef_4,
        artin_galois_prop_lem_68 hr, ← deriv_coeff_nat_deg_le_lem_6 z]
      simp only [Finset.card_empty, Nat.sub_zero, pow_zero, mul_one]
      ring
    rw [← Finset.mul_prod_erase _ _ h1, h_prod_mem_hyp_4, matrix_linear_le_lem_796, mul_assoc,
      Finset.mul_prod_erase _ (fun ψ => (artinGaloisDef_146 hr ψ).cardDef_4 z * (artinGaloisDef_146 hr ψ).lseriesCoeffDef z) h1,
      Finset.prod_mul_distrib, prod_mem_lem_114 hr hab z, ← dedekind_zeta_prod_mem_lem hr hab hz,
      ZetaLSeriesNs2.dedekind_zeta_discr_abs_eq_lem hFE L hz]
    ring
  have hdiff : ∀ ψ, Differentiable ℂ (F ψ) := by
    intro ψ
    by_cases h : ψ = 1
    · subst h
      rw [val_fld_1424]
      refine (ZetaLSeriesNs2.diff_eq_lem_56 hFE K).mul (fun z => ?_)
      refine DifferentiableAt.const_cpow (differentiableAt_id.div_const 2) (Or.inl ?_)
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero h_le_hyp_4022 hK0)
    · exact (hF ψ h).1
  have h_eq_hyp_5348 : Differentiable ℂ (fun z => ∏ ψ ∈ card_sum_dvd_lem K L, F ψ z) :=
    Differentiable.fun_finsetProd (fun ψ _ => hdiff ψ)
  have h_step_hyp_33862 := ZetaLSeriesNs2.diff_eq_lem_56 hFE L
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
  have heq : (fun z => ∏ ψ ∈ card_sum_dvd_lem K L, F ψ z) =ᶠ[nhds (2 : ℂ)] ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE L :=
    Filter.eventually_of_mem (hopen.mem_nhds h2) (fun z hz => key z hz)
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (fun z _ => h_eq_hyp_5348.analyticAt z) (fun z _ => h_step_hyp_33862.analyticAt z) isPreconnected_univ
    (Set.mem_univ 2) heq (Set.mem_univ s)

end

end ArtinGaloisNs2122
end Deduction
