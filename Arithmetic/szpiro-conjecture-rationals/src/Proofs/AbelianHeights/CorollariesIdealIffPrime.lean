module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module Rat.HeightOneSpectrum

private lemma ideal_iff_of_prime_spectrum_lem_6 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ ((primesEquiv v : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_intCast,
    ← span_natGenerator, Ideal.mem_span_singleton]
  rfl

private lemma ideal_norm_ideal_eq_of_prime_spectrum_lem_14 (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = primesEquiv v := by
  set p : ℕ := ↑(primesEquiv v)
  have hp : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    simpa using (ideal_iff_of_prime_spectrum_lem_6 v p).2 dvd_rfl
  have hdvd : Ideal.absNorm v.asIdeal ∣ p := by
    have := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 hp)
    rwa [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 ℚ)),
      Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_self, pow_one, Int.natAbs_natCast]
      at this
  exact ((primesEquiv v).2.eq_one_or_self_of_dvd _ hdvd).resolve_left
    fun h ↦ v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)

private lemma ideal_val_iff_of_prime_spectrum_coprime_lem {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b)
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    1 < v.valuation ℚ ((a : ℚ) / b) ↔ (b : 𝓞 ℚ) ∈ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ) a, ← map_intCast (algebraMap (𝓞 ℚ) ℚ) b, map_div₀]
  constructor
  · intro h
    by_contra hbv
    rw [v.valuation_eq_one_iff_notMem.2 hbv, div_one] at h
    exact (h.trans_le (v.valuation_le_one _)).false
  · intro hbv
    have hav : (a : 𝓞 ℚ) ∉ v.asIdeal := fun hav ↦ by
      obtain ⟨u, w, h⟩ := hab.map (Int.castRingHom (𝓞 ℚ))
      refine v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ ?_))
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hav) (Ideal.mul_mem_left _ _ hbv)
    have polynomial_rings_eq_lem_496 : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ b) ≠ 0 := by simpa using hb
    rw [v.valuation_eq_one_iff_notMem.2 hav, one_div]
    exact one_lt_inv_iff₀.2 ⟨zero_lt_iff.2 polynomial_rings_eq_lem_496, (v.valuation_lt_one_iff_mem _).2 hbv⟩

private lemma abelian_heights_le_of_coprime_lem {a b : ℤ} (hb : b ≠ 0) (hab : IsCoprime a b) :
    log (naturalRadical b.natAbs) ≤ IsPrimeSpectrumIdealNormIdealLtPred2 ((a : ℚ) / b) := by
  set S := {v : HeightOneSpectrum (𝓞 ℚ) | 1 < v.valuation ℚ ((a : ℚ) / b)}
  have hS : S.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {(b : 𝓞 ℚ)}) ?_).subset fun v core_arithmetic_eq_lem_15176 ↦ ?_
    · simpa [Ideal.zero_eq_bot] using hb
    · exact Ideal.dvd_span_singleton.2 ((ideal_val_iff_of_prime_spectrum_coprime_lem hb hab v).1 core_arithmetic_eq_lem_15176)
  have hsub : b.natAbs.primeFactors ⊆ hS.toFinset.image fun v ↦ (primesEquiv v : ℕ) := by
    intro p hp
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ :=
      (primesEquiv (R := 𝓞 ℚ)).surjective (⟨p, Nat.prime_of_mem_primeFactors hp⟩ : Nat.Primes)
    have hvp : (primesEquiv v : ℕ) = p := by rw [core_arithmetic_eq_lem_15176]
    refine Finset.mem_image.2 ⟨v, ?_, hvp⟩
    rw [Set.Finite.mem_toFinset]
    refine (ideal_val_iff_of_prime_spectrum_coprime_lem hb hab v).2 ((ideal_iff_of_prime_spectrum_lem_6 v b).2 ?_)
    rw [hvp, Int.natCast_dvd]
    exact Nat.dvd_of_mem_primeFactors hp
  rw [IsPrimeSpectrumIdealNormIdealLtPred2, finrank_self, Nat.cast_one, div_one]
  change _ ≤ ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, naturalRadical, Nat.cast_prod, log_prod fun p hp ↦ by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
  calc ∑ p ∈ b.natAbs.primeFactors, log (p : ℝ)
      ≤ ∑ p ∈ hS.toFinset.image fun v ↦ (primesEquiv v : ℕ), log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ log_natCast_nonneg p
    _ = ∑ v ∈ hS.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.sum_image fun v _ w _ h ↦ primesEquiv.injective (Subtype.ext h)]
        simp [ideal_norm_ideal_eq_of_prime_spectrum_lem_14]

private lemma log_height_le_lem_150 {a b : ℤ} (hb : b ≠ 0) :
    ht ((a : ℚ) / b) ≤ log ((max |a| |b| : ℤ) : ℝ) := by
  set q : ℚ := (a : ℚ) / b with hq
  have hnum : q.num ∣ a := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.num_dvd a hb
  have hden : (q.den : ℤ) ∣ b := by rw [hq, ← Rat.divInt_eq_div]; exact Rat.den_dvd a b
  have hle : ((max q.num.natAbs q.den : ℕ) : ℤ) ≤ max |a| |b| := by
    rw [Nat.cast_max, Int.natCast_natAbs]
    refine max_le_max ?_ (Int.le_of_dvd (abs_pos.2 hb) ((dvd_abs _ _).2 hden))
    rcases eq_or_ne a 0 with rfl | ha
    · simp [hq]
    · exact Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs _ _).2 hnum)
  rw [ht, Rat.logHeight₁_eq_log_max, finrank_self, Nat.cast_one, div_one]
  refine log_le_log (by positivity) ?_
  rw [← Int.cast_natCast]
  exact Int.cast_le.2 hle

theorem abelian_heights_eq_lem_1382 : IsCoprimeAbsNeZeroPred2 := fun _ _ hb hab ↦
  ⟨abelian_heights_le_of_coprime_lem hb hab, log_height_le_lem_150 hb⟩

end Corollaries
