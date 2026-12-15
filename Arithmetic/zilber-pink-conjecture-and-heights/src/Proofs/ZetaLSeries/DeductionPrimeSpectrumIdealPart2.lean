import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois

namespace Deduction

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace ZetaLSeriesNs6

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primeSpectrumIdealNormIdealDef (c : ZetaLSeriesNs6 K) (n : ℕ) : ℂ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0

variable (K) in
def mvpoly_poly_eq_lem : ZetaLSeriesNs6 K where
  toFun _ := 1
  modulus := ⊤
  inf_place_fld := ∅
  val_fld_6644 := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end ZetaLSeriesNs6

namespace ZetaLSeriesNs2

noncomputable def primeSpectrumIdealNormIdealDef_6 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

noncomputable def mvpolyPolyMatrixDef_100 (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  (hFE K).choose

variable (hFE : DedekindZetaDiscrDiffStruct) (K : Type) [Field K] [NumberField K]

theorem diff_eq_lem_56 : Differentiable ℂ (mvpolyPolyMatrixDef_100 hFE K) :=
  (hFE K).choose_spec.1

theorem dedekind_zeta_discr_abs_lt_lem (s : ℂ) : mvpolyPolyMatrixDef_100 hFE K (1 - s) = mvpolyPolyMatrixDef_100 hFE K s :=
  (hFE K).choose_spec.2.1 s

theorem dedekind_zeta_discr_abs_eq_lem {s : ℂ} (hs : 1 < s.re) : mvpolyPolyMatrixDef_100 hFE K s = s * (s - 1) *
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (hFE K).choose_spec.2.2 s hs

end ZetaLSeriesNs2

end Deduction
