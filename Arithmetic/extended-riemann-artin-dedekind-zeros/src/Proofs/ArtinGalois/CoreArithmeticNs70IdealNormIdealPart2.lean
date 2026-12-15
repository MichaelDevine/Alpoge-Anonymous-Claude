module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.MatrixLinear.CoreArithmeticNs70MatrixEq2414
public import Proofs.ArtinGalois.CoreArithmeticNs70CardSumMem
public import Proofs.CoreArithmetic.CoreArithmeticNs70ProdSumEq
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

namespace EulerProduct

theorem ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_4 (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

theorem ideal_norm_ideal_lt_of_prime_spectrum_lem_10 (v : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have h2 := ideal_norm_ideal_ne_zero_of_prime_spectrum_lem_4 v
  rw [Complex.norm_natCast_cpow_of_pos (by omega)]
  apply Real.rpow_lt_one_of_one_lt_of_neg
  · exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  · simp only [Complex.neg_re]
    linarith

end EulerProduct

open EulerProduct

theorem ideal_norm_ideal_eq_of_prime_spectrum_rep_lem [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsPrimeSpectrumRepPropPred ρ v (P v)) {s : ℂ}
    (hs : 1 < s.re) :
    HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
      (Complex.exp (repSumDef (zetaLseriesDef_10 ρ) s)) := by
  choose Q hQ h_eq_hyp_7032 σ hσ A hA h_step_hyp_15192 using hP
  have key : ∀ v, (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ =
      Complex.exp (∑' j, idealNormIdealPrimeSpectrumDef (zetaLseriesDef_10 ρ) s (v, j)) := by
    intro v
    have hz := ideal_norm_ideal_lt_of_prime_spectrum_lem_10 v hs
    have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, ∀ x, ((A v ^ k) x : V) = ρ (σ v ^ k) x := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Module.End.mul_apply, hA v, ih, pow_succ', map_mul, Module.End.mul_apply]
    have hAn : A v ^ orderOf (σ v) = 1 := by
      ext x
      rw [deriv_coeff_nat_deg_le_lem_6, pow_orderOf_eq_one, map_one]
      rfl
    obtain ⟨w, hw, h_step_hyp_55148⟩ := det_has_sum_eq_of_norm_lem (A v) (orderOf (σ v))
      (orderOf_pos (σ v)) hAn hz
    have h_abs_hyp_36 : (fun j : ℕ => idealNormIdealPrimeSpectrumDef (zetaLseriesDef_10 ρ) s (v, j)) = fun j : ℕ =>
        LinearMap.trace ℂ _ (A v ^ (j + 1)) * ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (j + 1) /
          ((j : ℂ) + 1) := by
      funext j
      simp only [idealNormIdealPrimeSpectrumDef]
      rw [artin_galois_eq_of_prime_spectrum_rep_lem ρ v (Q v) (hQ v) (h_eq_hyp_7032 v) (σ v) (hσ v) (A v) (hA v) (j + 1) (by omega),
        show -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) by push_cast; ring,
        Complex.cpow_nat_mul]
    rw [h_abs_hyp_36, hw.tsum_eq, h_step_hyp_55148, h_step_hyp_15192 v]
  rw [show (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => Complex.exp (∑' j, idealNormIdealPrimeSpectrumDef (zetaLseriesDef_10 ρ) s (v, j)) from funext key]
  exact has_prod_sum_eq_lem (idealNormIdealPrimeSpectrumDef (zetaLseriesDef_10 ρ) s) (artin_galois_prop_lem_480 (zetaLseriesDef_10 ρ) hs)

end ArtinDedekindLSeries.CoreArithmeticNs70
