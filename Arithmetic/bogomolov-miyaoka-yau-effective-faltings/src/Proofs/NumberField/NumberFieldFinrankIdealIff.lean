module
public import Proofs.Galois.GaloisNumberFieldTrace

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Module UniqueFactorizationMonoid

private lemma iff_of_ideal_lem_16 {R : Type*} [CommRing R]
    [IsDedekindDomain R] {P I : Ideal R} (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

private lemma of_ideal_ring_hom_lem_5 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem aux_lem_11399 : auxDef_13759 := by
  intro hloc F L _ _ _ _ _ _ S hS
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with h_step_47152
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have h_step_4961 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  rw [dvd_iff_normalizedFactors_le_normalizedFactors h_step_4961 hX, Multiset.le_iff_count]
  intro P
  by_cases h_step_12561 : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))
  swap
  · rw [Multiset.count_eq_zero_of_notMem h_step_12561]
    exact Nat.zero_le _
  have hPprime : Prime P := prime_of_normalized_factor P h_step_12561
  have hPirr : Irreducible P := hPprime.irreducible
  have h_step_22978 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors h_step_12561
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have h_step_2958 : P ∣ differentIdeal (𝓞 F) (𝓞 L) := dvd_of_mem_normalizedFactors h_step_12561
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_step_22978
  have h_step_53232 : w ∈ S := by
    by_contra h_step_53232
    exact dvd_differentIdeal_iff.mp h_step_2958 (hS w inferInstance hw h_step_53232 P inferInstance inferInstance)
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have aux_sym_5060 : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map f ≠ ⊥ :=
    fun I hI ↦ (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
  have aux_sym_1930 : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr aux_sym_1930
  have h_step_25925 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (iff_of_ideal_lem_16 h_step_25925 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [iff_of_ideal_lem_16 h_step_25925 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ := aux_sym_5060 _ (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (iff_of_ideal_lem_16 hPirr hY m).mpr le_rfl
  have aux_sym_3668 : ¬ P ^ (m + 1) ∣ Y := by
    rw [iff_of_ideal_lem_16 hPirr hY]
    omega
  have hnd := hloc F L P h_step_22978 (c + 1) m hnj hm1 aux_sym_3668
  rw [iff_of_ideal_lem_16 hPirr h_step_4961] at hnd
  have h_step_26873 : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, h_step_47152, h_step_26873]
    exact mul_dvd_mul (of_ideal_ring_hom_lem_5 f hc)
      (of_ideal_ring_hom_lem_5 f (Finset.dvd_prod_of_mem _ h_step_53232))
  have h_step_16289 := (iff_of_ideal_lem_16 hPirr hX m).mp (hm1.trans hYX)
  omega

end aux_sym_5167.aux_sym_6953
