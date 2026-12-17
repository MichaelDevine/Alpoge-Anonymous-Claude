import Mathlib
import Proofs.NumberField.NumberFieldPlaceIdeal19

namespace AuxNs288

namespace aux_sym_956

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem ideal_zmod_eq_of_prime_lem (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (h_step_13302 : ¬ p ∣ N) (aux_sym_6589 : (p : 𝓞 K) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = p ^ orderOf (p : ZMod N) := by
  have : Fact p.Prime := ⟨hp⟩
  have : v.asIdeal.IsPrime := v.isPrime
  have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa using aux_sym_6589)
  rw [← Ideal.pow_inertiaDeg p v.asIdeal,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K v.asIdeal h_step_13302]

end aux_sym_956

end AuxNs288
