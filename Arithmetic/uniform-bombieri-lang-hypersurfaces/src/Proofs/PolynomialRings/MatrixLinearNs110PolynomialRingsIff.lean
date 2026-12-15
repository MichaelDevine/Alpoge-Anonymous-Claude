import Proofs.ArtinGalois.MatrixLinearNs110ProdEqPred16

noncomputable section

namespace Arithmetic2.MilnorWood.MatrixLinearNs110

open NumberField Height Module Polynomial

namespace PolynomialRingsNs438

open UniqueFactorizationMonoid

theorem polynomial_rings_iff_of_ideal_irred_lem_2 {R : Type*} [CommRing R] [IsDedekindDomain R] {P I : Ideal R}
    (hP : Irreducible P) (hI : I ≠ ⊥) (k : ℕ) :
    P ^ k ∣ I ↔ k ≤ (normalizedFactors I).count P := by
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hP hI,
    normalize_eq, Nat.cast_le]

theorem polynomial_rings_dvd_of_ideal_lem {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    {I J : Ideal R} (h : I ∣ J) : I.map f ∣ J.map f := by
  obtain ⟨K, rfl⟩ := h
  exact ⟨K.map f, Ideal.map_mul _ _ _⟩

theorem ideal_finrank_le_of_galois_lem (hloc : AbelianHeights.GaloisIdealFinrankStruct2) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (P : Ideal (𝓞 L)) (hPprime : P.IsPrime) (h_ne_hyp_196 : P ≠ ⊥) (h_step_hyp_60128 : P.under (𝓞 F) ∈ S)
    (hX : Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
      (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥) :
    (normalizedFactors (differentIdeal (𝓞 F) (𝓞 L))).count P + 1 ≤
      (normalizedFactors (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)))).count P := by
  set f := algebraMap (𝓞 F) (𝓞 L)
  set n : ℕ := finrank F L
  set X : Ideal (𝓞 L) := Ideal.span {((n : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map f with h_step_hyp_53260
  have h_ideal_hyp_14 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have hPirr : Irreducible P := (Ideal.prime_of_isPrime h_ne_hyp_196 hPprime).irreducible
  set w := P.under (𝓞 F)
  have hw : w ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ne_hyp_196
  have hinj : Function.Injective f := FaithfulSMul.algebraMap_injective _ _
  have core_arithmetic_le_lem_1142 : ((n : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  set N : Ideal (𝓞 F) := Ideal.span {((n : ℕ) : 𝓞 F)}
  have hN : N ≠ ⊥ := (Ideal.span_singleton_eq_bot).not.mpr core_arithmetic_le_lem_1142
  have h_irred_hyp_52 : Irreducible w := (Ideal.prime_of_isPrime hw inferInstance).irreducible
  set c := (normalizedFactors N).count w
  have hc : w ^ c ∣ N := (polynomial_rings_iff_of_ideal_irred_lem_2 h_irred_hyp_52 hN c).mpr le_rfl
  have hc1 : ¬ w ^ (c + 1) ∣ N := by
    rw [polynomial_rings_iff_of_ideal_irred_lem_2 h_irred_hyp_52 hN]
    omega
  have hnj : ((n : ℕ) : 𝓞 F) ∉ w ^ (c + 1) := fun h ↦
    hc1 (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h))
  set Y := (w ^ (c + 1)).map f
  have hY : Y ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective hinj).not.mpr (pow_ne_zero _ hw)
  set m := (normalizedFactors Y).count P
  have hm1 : P ^ m ∣ Y := (polynomial_rings_iff_of_ideal_irred_lem_2 hPirr hY m).mpr le_rfl
  have matrix_linear_eq_zero_lem_508 : ¬ P ^ (m + 1) ∣ Y := by
    rw [polynomial_rings_iff_of_ideal_irred_lem_2 hPirr hY]
    omega
  have hnd := hloc F L P h_ne_hyp_196 (c + 1) m hnj hm1 matrix_linear_eq_zero_lem_508
  rw [polynomial_rings_iff_of_ideal_irred_lem_2 hPirr h_ideal_hyp_14] at hnd
  have h_mem_hyp_2074 : Ideal.span {((n : ℕ) : 𝓞 L)} = N.map f := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hYX : Y ∣ X := by
    have hsplit : Y = (w ^ c).map f * w.map f := by
      simp only [Y, pow_succ, Ideal.map_mul]
    rw [hsplit, h_step_hyp_53260, h_mem_hyp_2074]
    exact mul_dvd_mul (polynomial_rings_dvd_of_ideal_lem f hc) (polynomial_rings_dvd_of_ideal_lem f (Finset.dvd_prod_of_mem _ h_step_hyp_60128))
  have h_eq_hyp_2828 := (polynomial_rings_iff_of_ideal_irred_lem_2 hPirr hX m).mp (hm1.trans hYX)
  omega

theorem discr_finrank_dvd_lem (hloc : AbelianHeights.GaloisIdealFinrankStruct2) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (S : Finset (Ideal (𝓞 F)))
    (T : Finset (Ideal (𝓞 L)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w)
    (hT : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S) :
    differentIdeal (𝓞 F) (𝓞 L) * ∏ P ∈ T, P ∣
      Ideal.span {((finrank F L : ℕ) : 𝓞 L)} * (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) := by
  classical
  set X : Ideal (𝓞 L) := Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
    (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L)) with h_step_hyp_53260
  by_cases hX : X = ⊥
  · rw [hX, ← Ideal.zero_eq_bot]
    exact dvd_zero _
  have h_ideal_hyp_14 : differentIdeal (𝓞 F) (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  have h_prime_mem_hyp_4 : ∀ P ∈ T.val, Prime P := fun P hP ↦
    Ideal.prime_of_isPrime (hT P hP).2.1 (hT P hP).1
  have hPi : ∏ P ∈ T, P = T.val.prod := (Finset.prod_val T).symm
  have h_prod_ne_zero_hyp_10 : ∏ P ∈ T, P ≠ 0 := by
    rw [hPi]
    exact Multiset.prod_ne_zero_of_prime _ h_prime_mem_hyp_4
  have submodule_le_lem_172 : normalizedFactors (∏ P ∈ T, P) = T.val := by
    rw [hPi]
    exact normalizedFactors_prod_of_prime h_prime_mem_hyp_4
  rw [dvd_iff_normalizedFactors_le_normalizedFactors (mul_ne_zero h_ideal_hyp_14 h_prod_ne_zero_hyp_10) hX,
    normalizedFactors_mul h_ideal_hyp_14 h_prod_ne_zero_hyp_10, submodule_le_lem_172, Multiset.le_iff_count]
  intro P
  rw [Multiset.count_add]
  by_cases hP : P ∈ normalizedFactors (differentIdeal (𝓞 F) (𝓞 L)) ∨ P ∈ T
  · obtain ⟨hPp, h_ne_hyp_196, h_step_hyp_60128⟩ : P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S := by
      rcases hP with hP | hP
      · have hPprime : Prime P := prime_of_normalized_factor P hP
        have h_ne_hyp_196 : P ≠ ⊥ := ne_zero_of_mem_normalizedFactors hP
        have : P.IsPrime := Ideal.isPrime_of_prime hPprime
        refine ⟨this, h_ne_hyp_196, ?_⟩
        by_contra h_step_hyp_60128
        have hw : P.under (𝓞 F) ≠ ⊥ := mt Ideal.eq_bot_of_under_eq_bot h_ne_hyp_196
        exact dvd_differentIdeal_iff.mp (dvd_of_mem_normalizedFactors hP)
          (hS _ inferInstance hw h_step_hyp_60128 P inferInstance inferInstance)
      · exact hT P hP
    have h1 := ideal_finrank_le_of_galois_lem hloc F L S P hPp h_ne_hyp_196 h_step_hyp_60128 hX
    rw [← h_step_hyp_53260] at h1
    have h2 : T.val.count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp T.nodup P
    omega
  · simp only [not_or] at hP
    rw [Multiset.count_eq_zero.mpr hP.1, Multiset.count_eq_zero.mpr (by simpa using hP.2)]
    simp

attribute [local instance] FractionRing.liftAlgebra in
theorem ideal_norm_ideal_finrank_eq_lem_14 (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ finrank F L := by
  rw [Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]

theorem ideal_norm_ideal_finrank_mem_lem (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (S : Finset (Ideal (𝓞 F))) :
    Ideal.absNorm (Ideal.span {((finrank F L : ℕ) : 𝓞 L)} *
        (∏ w ∈ S, w).map (algebraMap (𝓞 F) (𝓞 L))) =
      finrank F L ^ finrank ℚ L * (∏ w ∈ S, Ideal.absNorm w) ^ finrank F L := by
  rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, ideal_norm_ideal_finrank_eq_lem_14, map_prod]

end PolynomialRingsNs438

theorem PolynomialRingsNs438 : IsArtinGaloisEqPred870 := by
  intro hloc sums F L _ _ _ _ _ _ S h_finite_hyp_166 h_sum_eq_zero_hyp
  classical
  have h_finite_hyp_14 : (InjSurjStruct L S).Finite := (sums.2.2.1 F L).2.1 S h_finite_hyp_166
  set S' : Finset (Ideal (𝓞 F)) := h_finite_hyp_166.toFinset.image (fun w ↦ w.maximalIdeal.asIdeal)
    with hS'
  set T : Finset (Ideal (𝓞 L)) := h_finite_hyp_14.toFinset.image (fun v ↦ v.maximalIdeal.asIdeal)
    with hT
  have hunr : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw coeff_ne_zero_of_val_lem hnot
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) := ⟨w, hw, coeff_ne_zero_of_val_lem⟩
    have core_arithmetic_eq_lem_15176 : (FinitePlace.mk v).maximalIdeal = v := FinitePlace.maximalIdeal_mk v
    have hmem : FinitePlace.mk v ∉ S := fun h ↦
      hnot (Finset.mem_image.mpr ⟨_, h_finite_hyp_166.mem_toFinset.mpr h, by rw [core_arithmetic_eq_lem_15176]⟩)
    have := h_sum_eq_zero_hyp _ hmem
    rwa [core_arithmetic_eq_lem_15176] at this
  have h_prime_mem_hyp_6 : ∀ P ∈ T, P.IsPrime ∧ P ≠ ⊥ ∧ P.under (𝓞 F) ∈ S' := by
    intro P hP
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨w, hw, hvw⟩ := h_finite_hyp_14.mem_toFinset.mp core_arithmetic_eq_lem_15176
    refine ⟨v.maximalIdeal.isPrime, v.maximalIdeal.ne_bot, ?_⟩
    rw [hvw]
    exact Finset.mem_image.mpr ⟨w, h_finite_hyp_166.mem_toFinset.mpr hw, rfl⟩
  have h_inj_hyp_332 : ∀ x ∈ h_finite_hyp_166.toFinset, ∀ y ∈ h_finite_hyp_166.toFinset,
      (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace F ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have h_inj_hyp_92 : ∀ x ∈ h_finite_hyp_14.toFinset, ∀ y ∈ h_finite_hyp_14.toFinset,
      (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) x =
        (fun w : FinitePlace L ↦ w.maximalIdeal.asIdeal) y → x = y := fun x _ y _ h ↦
    FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective h)
  have hpS : primeSum S = ∑ w ∈ S', Real.log (Ideal.absNorm w) := by
    rw [primeSum, finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_166, hS', Finset.sum_image h_inj_hyp_332]
  have h_step_hyp_53576 : primeSum (InjSurjStruct L S) = ∑ P ∈ T, Real.log (Ideal.absNorm P) := by
    rw [primeSum, finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_14, hT, Finset.sum_image h_inj_hyp_92]
  have h_lt_hyp_888 : ∀ w ∈ S', (0 : ℝ) < Ideal.absNorm w := by
    intro w hw
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have h_lt_hyp_200 : ∀ P ∈ T, (0 : ℝ) < Ideal.absNorm P := by
    intro P hP
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hP
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot)
  have hdvd := PolynomialRingsNs438.discr_finrank_dvd_lem hloc F L S' T hunr h_prime_mem_hyp_6
  have log_height_le_lem_26 := map_dvd Ideal.absNorm hdvd
  rw [map_mul, PolynomialRingsNs438.ideal_norm_ideal_finrank_mem_lem, map_prod] at log_height_le_lem_26
  have hn : 0 < finrank F L := finrank_pos
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  have hD : (0 : ℝ) < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) := by
    have := Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 L))
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_mem_hyp_110 : (0 : ℝ) < ∏ w ∈ S', (Ideal.absNorm w : ℝ) := Finset.prod_pos h_lt_hyp_888
  have h_mem_hyp_1930 : (0 : ℝ) < ∏ P ∈ T, (Ideal.absNorm P : ℝ) := Finset.prod_pos h_lt_hyp_200
  have hpos : (0 : ℝ) < (finrank F L : ℝ) ^ finrank ℚ L *
      (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L :=
    mul_pos (pow_pos hn' _) (pow_pos h_mem_hyp_110 _)
  have hle : (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
      ∏ P ∈ T, (Ideal.absNorm P : ℝ) ≤
      (finrank F L : ℝ) ^ finrank ℚ L * (∏ w ∈ S', (Ideal.absNorm w : ℝ)) ^ finrank F L := by
    have := Nat.le_of_dvd (by exact_mod_cast hpos) log_height_le_lem_26
    exact_mod_cast this
  have key := Real.log_le_log (mul_pos hD h_mem_hyp_1930) hle
  rw [Real.log_mul hD.ne' h_mem_hyp_1930.ne', Real.log_prod (fun P hP ↦ (h_lt_hyp_200 P hP).ne'),
    Real.log_mul (pow_pos hn' _).ne' (pow_pos h_mem_hyp_110 _).ne', Real.log_pow, Real.log_pow,
    Real.log_prod (fun w hw ↦ (h_lt_hyp_888 w hw).ne')] at key
  have h_finrank_hyp_4 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hDF : 0 < |(NumberField.discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h_abs_hyp_98 : |(NumberField.discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) *
        |(NumberField.discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, h_finrank_hyp_4]
    push_cast
    ring
  have h_log_abs_hyp_6 : Real.log |(NumberField.discr L : ℝ)| =
      Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) +
        finrank F L * Real.log |(NumberField.discr F : ℝ)| := by
    rw [h_abs_hyp_98, Real.log_mul hD.ne' (pow_pos hDF _).ne', Real.log_pow]
  rw [h_log_abs_hyp_6, hpS, h_step_hyp_53576]
  linarith

end Arithmetic2.MilnorWood.MatrixLinearNs110
