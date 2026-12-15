import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem ideal_norm_ideal_eq_of_prime_spectrum_lem_28 (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (h_dvd_hyp_62 : ¬ p ∣ N) (core_arithmetic_eq_lem_15176 : (p : 𝓞 K) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = p ^ orderOf (p : ZMod N) := by
  have : Fact p.Prime := ⟨hp⟩
  have : v.asIdeal.IsPrime := v.isPrime
  have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa using core_arithmetic_eq_lem_15176)
  rw [← Ideal.pow_inertiaDeg p v.asIdeal,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K v.asIdeal h_dvd_hyp_62]

end SchemeSetting

end Deduction
