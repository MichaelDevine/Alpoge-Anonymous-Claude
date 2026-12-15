module
public import Proofs.ArtinGalois.PolynomialRingsNs496MvpolyPoly376

@[expose] public section

namespace Arithmetic2.V.PolynomialRingsNs496

open NumberField IsDedekindDomain MvPolynomial AbcStatement

noncomputable def IsIdealIffPred8 : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem abelian_heights_iff_of_ideal_lem_6 (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    IsIdealIffPred8 x ∈ I.map IsIdealIffPred8 ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective IsIdealIffPred8 IsIdealIffPred8.surjective).1 h
    exact IsIdealIffPred8.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem IsIdealIffPred8

theorem ideal_norm_ideal_eq_lem_16 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map IsIdealIffPred8) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map IsIdealIffPred8) IsIdealIffPred8 rfl).toEquiv

theorem ideal_norm_ideal_eq_lem_18 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map IsIdealIffPred8 := by
  rw [ideal_norm_ideal_eq_lem_16]
  exact Int.ideal_span_absNorm_eq_self _

theorem ideal_norm_ideal_iff_lem_4 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, ideal_norm_ideal_eq_lem_18, ← abelian_heights_iff_of_ideal_lem_6, map_intCast, Int.cast_id]

theorem ideal_norm_ideal_eq_of_prime_spectrum_lem_26 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have matrix_eq_zero_lem_168 : (v.asIdeal.map IsIdealIffPred8).IsPrime := Ideal.map_isPrime_of_equiv IsIdealIffPred8
  rw [← ideal_norm_ideal_eq_lem_18] at matrix_eq_zero_lem_168
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 matrix_eq_zero_lem_168)

theorem ideal_norm_ideal_iff_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n := by
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← ideal_norm_ideal_iff_lem_4, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem prime_spectrum_ideal_norm_eq_of_inj_lem_2 : Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map IsIdealIffPred8 = w.asIdeal.map IsIdealIffPred8 := by
    rw [← ideal_norm_ideal_eq_lem_18, ← ideal_norm_ideal_eq_lem_18, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← abelian_heights_iff_of_ideal_lem_6, h', abelian_heights_iff_of_ideal_lem_6]

variable {k : ℕ}

theorem ideal_norm_ideal_mem_of_prime_spectrum_val_lem_4 (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (core_arithmetic_eq_lem_15176 : ∀ j : Fin 1, ∃ b : Fin (k + 2), v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (mvpolyPolyProdDef_28 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)) :
    Ideal.absNorm v.asIdeal ∈ (∏ j, a j).natAbs.primeFactors := by
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hdvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ ∏ j, a j := by
    by_contra hnd
    have matrix_linear_le_lem_796 : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := by
      intro i
      by_contra hi
      exact hnd (((ideal_norm_ideal_iff_of_prime_spectrum_lem_2 v (a i)).1 hi).trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
    obtain ⟨b, hb⟩ := core_arithmetic_eq_lem_15176 0
    simp only [mvpolyPolyProdDef_28, map_prod, aeval_X, map_div₀, matrix_linear_le_lem_796, div_one, Finset.prod_const_one, one_pow] at hb
    exact lt_irrefl _ hb
  rw [Nat.mem_primeFactors]
  exact ⟨ideal_norm_ideal_eq_of_prime_spectrum_lem_26 v, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 mvpoly_poly_tot_deg_le_lem_206⟩

theorem abelian_heights_prop_lem_548 (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) :
    (artinGaloisDef_110 k).IsPrimeSpectrumIdealNormIdealLtPred4 (F := ℚ) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) ≤
      Real.log (naturalRadical (∏ j, a j).natAbs) := by
  unfold Pair.IsPrimeSpectrumIdealNormIdealLtPred4
  rw [Module.finrank_self, Nat.cast_one, div_one]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ∀ j : Fin 1, ∃ b : Fin (k + 2),
    v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (mvpolyPolyProdDef_28 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)} with hS
  change ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S ⊆
      (((∏ j, a j).natAbs.primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    exact ideal_norm_ideal_mem_of_prime_spectrum_val_lem_4 a ha v core_arithmetic_eq_lem_15176
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    prime_spectrum_ideal_norm_eq_of_inj_lem_2.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (naturalRadical (∏ j, a j).natAbs : ℝ) := by
        rw [naturalRadical, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end Arithmetic2.V.PolynomialRingsNs496
