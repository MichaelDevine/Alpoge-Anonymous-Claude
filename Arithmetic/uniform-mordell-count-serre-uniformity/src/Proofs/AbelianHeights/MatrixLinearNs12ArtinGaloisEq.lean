module
public import Proofs.AbelianHeights.MatrixLinearNs12PrimeSpectrum68

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IsDedekindDomain NumberField

namespace AbelianHeightsNs428

theorem artin_galois_eq_lem_790 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) :
    ∃ v : HeightOneSpectrum (𝓞 F), w.asIdeal.under (𝓞 F) = v.asIdeal :=
  ⟨⟨w.asIdeal.under (𝓞 F), inferInstance, Ideal.under_ne_bot (𝓞 F) w.ne_bot⟩, rfl⟩

theorem abelian_heights_eq_of_prime_spectrum_lem_6 {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)) (x : F)
    (h : w.asIdeal.under (𝓞 F) = v.asIdeal) :
    valPrimeSpectrumDef_6 w (algebraMap F L x) = w.asIdeal.ramificationIdx (𝓞 F) * valPrimeSpectrumDef_6 v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  have he : v.asIdeal.ramificationIdx' w.asIdeal = w.asIdeal.ramificationIdx (𝓞 F) :=
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
  rw [valPrimeSpectrumDef_6, valPrimeSpectrumDef_6, ← HeightOneSpectrum.valuation_liesOver (A := 𝓞 F) (K := F) (B := 𝓞 L) L v w x, he,
    WithZero.log_pow, nsmul_eq_mul, mul_neg]

end AbelianHeightsNs428

theorem abelian_heights_eq_lem_1734 : AbelianHeightsNs428 := fun _ _ _ _ _ _ _ =>
  ⟨AbelianHeightsNs428.artin_galois_eq_lem_790, AbelianHeightsNs428.abelian_heights_eq_of_prime_spectrum_lem_6⟩

end Arithmetic2.Variants.MatrixLinearNs12
