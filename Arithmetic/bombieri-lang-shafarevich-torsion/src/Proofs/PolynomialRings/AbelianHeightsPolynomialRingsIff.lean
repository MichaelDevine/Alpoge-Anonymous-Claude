module
public import Proofs.ArtinGalois.AbelianHeightsGaloisIdealDiscr

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Module UniqueFactorizationMonoid

private lemma polynomial_rings_iff_of_ideal_irred_lem {R : Type*} [CommRing R]
    [IsDedekindDomain R] {P I : Ideal R} (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

private lemma polynomial_rings_dvd_of_ideal_lem_2 {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem polynomial_rings_eq_lem_2488 : IsArtinGaloisEqPred2186 := by
  intro hloc F L _ _ _ _ _ _ S hS
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with h_step_hyp_53260
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have h_ideal_hyp_14 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  rw [dvd_iff_normalizedFactors_le_normalizedFactors h_ideal_hyp_14 hX, Multiset.le_iff_count]
  intro P
  by_cases h_mem_hyp_1020 : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))
  swap
  · rw [Multiset.count_eq_zero_of_notMem h_mem_hyp_1020]
    exact Nat.zero_le _
  have hPprime : Prime P := prime_of_normalized_factor P h_mem_hyp_1020
  have hPirr : Irreducible P := hPprime.irreducible
  have h_ne_hyp_196 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors h_mem_hyp_1020
  have : P.IsPrime := Ideal.isPrime_of_prime hPprime
  have h_ideal_dvd_hyp_2 : P ∣ differentIdeal (𝓞 F) (𝓞 L) := dvd_of_mem_normalizedFactors h_mem_hyp_1020
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ne_hyp_196
  have h_step_hyp_60128 : w ∈ S := by
    by_contra h_step_hyp_60128
    exact dvd_differentIdeal_iff.mp h_ideal_dvd_hyp_2 (hS w inferInstance hw h_step_hyp_60128 P inferInstance inferInstance)
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have mvpoly_poly_coeff_eq_lem_106 : ∀ I : Ideal (𝓞 F), I ≠ ⊥ → I.map f ≠ ⊥ :=
    fun I hI ↦ (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr hI
  have core_arithmetic_le_lem_1142 : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr core_arithmetic_le_lem_1142
  have h_irred_hyp_52 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (polynomial_rings_iff_of_ideal_irred_lem h_irred_hyp_52 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [polynomial_rings_iff_of_ideal_irred_lem h_irred_hyp_52 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ := mvpoly_poly_coeff_eq_lem_106 _ (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (polynomial_rings_iff_of_ideal_irred_lem hPirr hY m).mpr le_rfl
  have matrix_linear_eq_zero_lem_508 : ¬ P ^ (m + 1) ∣ Y := by
    rw [polynomial_rings_iff_of_ideal_irred_lem hPirr hY]
    omega
  have hnd := hloc F L P h_ne_hyp_196 (c + 1) m hnj hm1 matrix_linear_eq_zero_lem_508
  rw [polynomial_rings_iff_of_ideal_irred_lem hPirr h_ideal_hyp_14] at hnd
  have h_mem_hyp_2074 : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, h_step_hyp_53260, h_mem_hyp_2074]
    exact mul_dvd_mul (polynomial_rings_dvd_of_ideal_lem_2 f hc)
      (polynomial_rings_dvd_of_ideal_lem_2 f (Finset.dvd_prod_of_mem _ h_step_hyp_60128))
  have h_eq_hyp_2828 := (polynomial_rings_iff_of_ideal_irred_lem hPirr hX m).mp (hm1.trans hYX)
  omega

end Arithmetic2.AbelianHeights
