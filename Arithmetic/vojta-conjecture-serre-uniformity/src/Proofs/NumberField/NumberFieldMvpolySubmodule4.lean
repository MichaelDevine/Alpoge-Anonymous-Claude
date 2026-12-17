module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom3

@[expose] public section

namespace aux_sym_5167.V.AuxNs1561

open NumberField IsDedekindDomain MvPolynomial aux_sym_4157

noncomputable def ringHomDef_50 : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv

theorem iff_of_ideal_lem_43 (I : Ideal (𝓞 ℚ)) (x : 𝓞 ℚ) :
    ringHomDef_50 x ∈ I.map ringHomDef_50 ↔ x ∈ I := by
  constructor
  · intro h
    obtain ⟨y, hy, hyx⟩ :=
      (Ideal.mem_map_iff_of_surjective ringHomDef_50 ringHomDef_50.surjective).1 h
    exact ringHomDef_50.injective hyx ▸ hy
  · exact Ideal.mem_map_of_mem ringHomDef_50

theorem ideal_eq_lem_33 (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm I = Ideal.absNorm (I.map ringHomDef_50) := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact Nat.card_congr (Ideal.quotientEquiv I (I.map ringHomDef_50) ringHomDef_50 rfl).toEquiv

theorem ideal_eq_lem_34 (I : Ideal (𝓞 ℚ)) :
    Ideal.span {((Ideal.absNorm I : ℕ) : ℤ)} = I.map ringHomDef_50 := by
  rw [ideal_eq_lem_33]
  exact Int.ideal_span_absNorm_eq_self _

theorem ideal_iff_lem_12 (I : Ideal (𝓞 ℚ)) (n : ℤ) :
    (n : 𝓞 ℚ) ∈ I ↔ ((Ideal.absNorm I : ℕ) : ℤ) ∣ n := by
  rw [← Ideal.mem_span_singleton, ideal_eq_lem_34, ← iff_of_ideal_lem_43, map_intCast, Int.cast_id]

theorem ideal_prime_lem_3 (v : HeightOneSpectrum (𝓞 ℚ)) : (Ideal.absNorm v.asIdeal).Prime := by
  haveI := v.isPrime
  have aux_sym_5952 : (v.asIdeal.map ringHomDef_50).IsPrime := Ideal.map_isPrime_of_equiv ringHomDef_50
  rw [← ideal_eq_lem_34] at aux_sym_5952
  have h0 : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact Nat.prime_iff_prime_int.2 ((Ideal.span_singleton_prime h0).1 aux_sym_5952)

theorem ideal_iff_lem_8 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≠ 1 ↔ ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ n := by
  have h2 : v.valuation ℚ (n : ℚ) = v.intValuation (n : 𝓞 ℚ) := by
    have := HeightOneSpectrum.valuation_of_algebraMap (K := ℚ) v (n : 𝓞 ℚ)
    simpa using this
  rw [h2, ← ideal_iff_lem_12, ← HeightOneSpectrum.intValuation_lt_one_iff_mem]
  exact ⟨fun h => lt_of_le_of_ne (HeightOneSpectrum.intValuation_le_one v _) h, ne_of_lt⟩

theorem ideal_injective_lem_2 : Function.Injective fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal := by
  intro v w h
  have h1 : Ideal.absNorm v.asIdeal = Ideal.absNorm w.asIdeal := h
  have h' : v.asIdeal.map ringHomDef_50 = w.asIdeal.map ringHomDef_50 := by
    rw [← ideal_eq_lem_34, ← ideal_eq_lem_34, h1]
  apply HeightOneSpectrum.ext
  ext x
  rw [← iff_of_ideal_lem_43, h', iff_of_ideal_lem_43]

variable {k : ℕ}

theorem ideal_prod_mem_of_aeval_lem (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) (v : HeightOneSpectrum (𝓞 ℚ))
    (aux_sym_6589 : ∀ j : Fin 1, ∃ b : Fin (k + 2), v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (mvpolyProdDef_10 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)) :
    Ideal.absNorm v.asIdeal ∈ (∏ j, a j).natAbs.primeFactors := by
  have aux_sym_8200 : ∏ j, a j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => ha j
  have hdvd : ((Ideal.absNorm v.asIdeal : ℕ) : ℤ) ∣ ∏ j, a j := by
    by_contra hnd
    have aux_sym_3753 : ∀ i, v.valuation ℚ (a i : ℚ) = 1 := by
      intro i
      by_contra hi
      exact hnd (((ideal_iff_lem_8 v (a i)).1 hi).trans (Finset.dvd_prod_of_mem a (Finset.mem_univ i)))
    obtain ⟨b, hb⟩ := aux_sym_6589 0
    simp only [mvpolyProdDef_10, map_prod, aeval_X, map_div₀, aux_sym_3753, div_one, Finset.prod_const_one, one_pow] at hb
    exact lt_irrefl _ hb
  rw [Nat.mem_primeFactors]
  exact ⟨ideal_prime_lem_3 v, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 aux_sym_8200⟩

theorem log_prod_le_lem (a : Fin (k + 2) → ℤ) (ha : ∀ i, a i ≠ 0) :
    (finsetDef_20 k).logSumDef_13 (F := ℚ) (fun i : Fin (k + 2) => (a i : ℚ) / a 0) ≤
      Real.log (aux_sym_9553 (∏ j, a j).natAbs) := by
  unfold Pair.logSumDef_13
  rw [Module.finrank_self, Nat.cast_one, div_one]
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | ∀ j : Fin 1, ∃ b : Fin (k + 2),
    v.valuation ℚ (aeval (fun i => (a i : ℚ) / a 0) (mvpolyProdDef_10 k)) <
      v.valuation ℚ ((a b : ℚ) / a 0) ^ (k + 2)} with hS
  change ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) ≤ _
  have hsub : (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S ⊆
      (((∏ j, a j).natAbs.primeFactors : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨v, aux_sym_6589, rfl⟩
    exact ideal_prod_mem_of_aeval_lem a ha v aux_sym_6589
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) S :=
    ideal_injective_lem_2.injOn
  have hfin : ((fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S).Finite :=
    (Finset.finite_toSet _).subset hsub
  calc ∑ᶠ v ∈ S, Real.log ((Ideal.absNorm v.asIdeal : ℕ) : ℝ)
      = ∑ᶠ p ∈ (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) '' S, Real.log (p : ℝ) :=
        (finsum_mem_image (f := fun p : ℕ => Real.log (p : ℝ)) hinj).symm
    _ = ∑ p ∈ hfin.toFinset, Real.log (p : ℝ) := finsum_mem_eq_finite_toFinset_sum _ hfin
    _ ≤ ∑ p ∈ (∏ j, a j).natAbs.primeFactors, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hfin.toFinset_subset.mpr hsub)
          (fun p _ _ => Real.log_natCast_nonneg p)
    _ = Real.log (aux_sym_9553 (∏ j, a j).natAbs : ℝ) := by
        rw [aux_sym_9553, Nat.cast_prod, Real.log_prod]
        intro p hp
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

end aux_sym_5167.V.AuxNs1561
