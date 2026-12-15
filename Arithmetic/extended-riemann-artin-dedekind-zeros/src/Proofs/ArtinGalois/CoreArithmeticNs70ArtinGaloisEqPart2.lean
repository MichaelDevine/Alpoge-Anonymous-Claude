module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.CoreArithmeticNs70NormLePrime
public import Proofs.ArtinGalois.CoreArithmeticNs70IdealCardMem
public import Proofs.ZetaLSeries.ZetaLSeriesNs20IdealPrimeIdeal

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem artin_galois_eq_of_galois_lem_28 [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : ZetaLSeriesNs6 K)
    (hc : IsIdealGaloisMemPred ψ c) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (repSumDef (fun g => (ψ g : ℂ)) s) = c.lseriesCoeffDef s := by
  have hS := artin_galois_prop_lem_480 (fun g : Gal(L/K) => (ψ g : ℂ)) hs
  have core_arithmetic_prop_lem_2620 : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, idealNormIdealPrimeSpectrumDef (fun g : Gal(L/K) => (ψ g : ℂ)) s (v, j) =
        -Complex.log (1 - ZetaLSeriesNs20.idealDef_140 c s v.asIdeal) := by
    intro v
    refine Eq.trans ?_ (ZetaLSeriesNs20.has_sum_prop_of_norm_lem
      (ZetaLSeriesNs20.norm_lt_of_ideal_prime_lem c hs v.isPrime v.ne_bot)).tsum_eq
    refine tsum_congr fun j => ?_
    have he : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [idealNormIdealPrimeSpectrumDef, ideal_eq_of_prime_spectrum_galois_lem ψ c hc v (j + 1) (by omega), ZetaLSeriesNs20.zeta_lseries_eq_of_ideal_lem_4,
      mul_pow, he, Complex.cpow_nat_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [repSumDef, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr core_arithmetic_prop_lem_2620,
    ← ZetaLSeriesNs20.ideal_prime_sum_ne_lem c hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - ZetaLSeriesNs20.idealDef_140 c s P.1))]
  rfl

end ArtinDedekindLSeries.CoreArithmeticNs70
