module
public import Proofs.Galois.GaloisIntermediateFieldNumberField38

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs6557

open IsDedekindDomain NumberField

namespace AuxNs3878

variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_1832 (v : HeightOneSpectrum (𝓞 F)) {r : 𝓞 F} (hr : r ≠ 0) :
    AuxNs3019.aux_sym_7900 v (algebraMap (𝓞 F) F r) =
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {r})).factors := by
  unfold AuxNs3019.aux_sym_7900
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_if_neg v hr,
    WithZero.log_exp, neg_neg]

theorem ideal_of_prime_lem_5 (v : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (aux_sym_6589 : v.valuation F (p : F) < 1) : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hmem : ((p : ℤ) : 𝓞 F) ∈ v.asIdeal := by
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) v (p : 𝓞 F)).1
      (by simpa using aux_sym_6589)
    simpa using h
  exact (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr hmem

end AuxNs3878

open AuxNs3878 in
theorem aux_lem_10378 : AuxNs3878 := by
  intro F _ _ v p hp aux_sym_6589
  have h_step_53634 := ideal_of_prime_lem_5 v hp aux_sym_6589
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_step_26873 : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  have aux_sym_5060 : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 F)) = Ideal.span {(p : 𝓞 F)} := by
    rw [Ideal.map_span, Set.image_singleton]
    simp
  have h_step_38071 : (p : F) = algebraMap (𝓞 F) F (p : 𝓞 F) := by simp
  rw [h_step_38071, aux_sym_1832 v hp0, ← Ideal.ramificationIdx'_eq_ramificationIdx _ _ h_step_26873,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count (by rw [aux_sym_5060]; simpa [Ideal.span_singleton_eq_bot] using hp0) v.isPrime v.ne_bot,
    aux_sym_5060, Ideal.count_associates_factors_eq ?_ v.isPrime v.ne_bot]
  · simpa [Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hp0

end aux_sym_5167.AuxNs2404.AuxNs6557
