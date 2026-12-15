import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma prod_mem_of_prime_lem_2 {R : Type} [CommRing R] [IsDomain R] {Q : ℕ} (hQ : Q.Prime)
    {ζ : R} (hζ : IsPrimitiveRoot ζ Q) : (Q : R) = ∏ a ∈ primitiveRoots Q R, (1 - a) := by
  have : Fact Q.Prime := ⟨hQ⟩
  rw [← Polynomial.eval_one_cyclotomic_prime (R := R) (p := Q),
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hζ, Polynomial.eval_prod]
  simp

private lemma artin_galois_eq_of_ideal_prime_lem_6 {R : Type} [CommRing R] [IsDomain R] {Q : ℕ}
    (hQ : Q.Prime) {ζ η : R} (hζ : IsPrimitiveRoot ζ Q) (hη : η ^ Q = 1) {P : Ideal R}
    (hQP : (Q : R) ∉ P) (h : η - ζ ∈ P) : η = ζ := by
  by_contra hne'
  have h_step_hyp_25500 : ζ ^ Q = 1 := hζ.pow_eq_one
  have matrix_linear_le_lem_796 : ζ ^ (Q - 1) * ζ = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hQ.one_lt.le, h_step_hyp_25500]
  set ν : R := ζ ^ (Q - 1) * η with h_step_hyp_8420
  have h_step_hyp_47486 : ν ^ Q = 1 := by
    rw [h_step_hyp_8420, mul_pow, hη, mul_one, ← pow_mul, mul_comm (Q - 1) Q, pow_mul, h_step_hyp_25500, one_pow]
  have h_le_hyp_8874 : ν ≠ 1 := by
    intro h1
    apply hne'
    calc η = (ζ ^ (Q - 1) * ζ) * η := by rw [matrix_linear_le_lem_796, one_mul]
      _ = ζ * ν := by rw [h_step_hyp_8420]; ring
      _ = ζ := by rw [h1, mul_one]
  have hν : IsPrimitiveRoot ν Q := by
    rw [IsPrimitiveRoot.iff_orderOf]
    rcases hQ.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one h_step_hyp_47486) with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) h_le_hyp_8874
    · exact h
  have h_mem_hyp_3044 : 1 - ν ∈ P := by
    have : (1 : R) - ν = -(ζ ^ (Q - 1)) * (η - ζ) := by
      rw [h_step_hyp_8420]
      linear_combination (-1 : R) * matrix_linear_le_lem_796
    rw [this]
    exact P.mul_mem_left _ h
  apply hQP
  rw [prod_mem_of_prime_lem_2 hQ hζ]
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ ((mem_primitiveRoots hQ.pos).2 hν)) h_mem_hyp_3044

private lemma artin_galois_dvd_of_prime_lem_4 {R : Type} [CommRing R] [IsDomain R] {Q : ℕ} (hQ : Q.Prime)
    {ζ : R} (hζ : IsPrimitiveRoot ζ Q) : (1 - ζ) ^ (Q - 1) ∣ (Q : R) := by
  have : NeZero Q := ⟨hQ.ne_zero⟩
  rw [prod_mem_of_prime_lem_2 hQ hζ]
  have hcard : (primitiveRoots Q R).card = Q - 1 := by
    rw [hζ.card_primitiveRoots, Nat.totient_prime hQ]
  rw [← hcard, ← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro a ha
  rw [mem_primitiveRoots hQ.pos] at ha
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one ha.pow_eq_one
  simpa [one_pow] using sub_dvd_pow_sub_pow (1 : R) ζ i

private lemma artin_galois_le_of_ideal_prime_lem_8 {M : Type} [Field M] [NumberField M] {Q : ℕ}
    (hQ : Q.Prime) {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (P : Ideal (𝓞 M)) [h_step_hyp_1450 : P.IsMaximal]
    [P.LiesOver (Ideal.span {(Q : ℤ)})] : Q - 1 ≤ P.ramificationIdx ℤ := by
  have : NeZero Q := ⟨hQ.ne_zero⟩
  have : P.IsPrime := h_step_hyp_1450.isPrime
  have hQP : (Q : 𝓞 M) ∈ P := by
    have h := Ideal.over_def P (Ideal.span {(Q : ℤ)})
    have : (Q : ℤ) ∈ P.under ℤ := h ▸ Ideal.mem_span_singleton_self _
    simpa using this
  have h1 : 1 - ζ ∈ P := by
    rw [prod_mem_of_prime_lem_2 hQ hζ] at hQP
    obtain ⟨a, ha, h_supp_mem_hyp_66⟩ := Ideal.IsPrime.prod_mem_iff.mp hQP
    rw [mem_primitiveRoots hQ.pos] at ha
    obtain ⟨j, -, hj⟩ := ha.eq_pow_of_pow_eq_one hζ.pow_eq_one
    rw [← hj]
    exact Ideal.mem_of_dvd _ (by simpa [one_pow] using sub_dvd_pow_sub_pow (1 : 𝓞 M) a j) h_supp_mem_hyp_66
  have mvpoly_poly_coeff_eq_lem_106 : (Ideal.span {(Q : ℤ)}).map (algebraMap ℤ (𝓞 M)) = Ideal.span {(Q : 𝓞 M)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have coeff_ne_zero_of_val_lem : (Ideal.span {(Q : ℤ)}).map (algebraMap ℤ (𝓞 M)) ≠ ⊥ := by
    rw [mvpoly_poly_coeff_eq_lem_106, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hQ.ne_zero
  have hle : (Ideal.span {(Q : ℤ)}).map (algebraMap ℤ (𝓞 M)) ≤ P ^ (Q - 1) := by
    rw [mvpoly_poly_coeff_eq_lem_106, Ideal.span_le, Set.singleton_subset_iff]
    have hs : Ideal.span {1 - ζ} ≤ P := by rwa [Ideal.span_le, Set.singleton_subset_iff]
    refine Ideal.pow_right_mono hs (Q - 1) ?_
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact artin_galois_dvd_of_prime_lem_4 hQ hζ
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(Q : ℤ)}) P coeff_ne_zero_of_val_lem]
  exact (FiniteMultiplicity.of_not_isUnit (by rw [Ideal.isUnit_iff]; exact h_step_hyp_1450.ne_top) coeff_ne_zero_of_val_lem
    ).le_multiplicity_of_pow_dvd (Ideal.dvd_iff_le.mpr hle)

private lemma artin_galois_prop_of_galois_prime_lem_6 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] {Q₁ Q₂ : ℕ} {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁)
    (hζ₂ : IsPrimitiveRoot ζ₂ Q₂)
    (h_step_hyp_23158 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) (coeff_ne_zero_of_val_lem : Q₁ ≠ Q₂)
    (hd₁ : ¬ (Q₁ : ℤ) ∣ NumberField.discr L) (η : 𝓞 M) (hη : IsPrimitiveRoot η Q₁) :
    ∃ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) ∧ g • ζ₂ = ζ₂ ∧
      g • ζ₁ = η := by
  classical
  have h_step_hyp_57490 : Prime (Q₁ : ℤ) := Nat.prime_iff_prime_int.mp hQ₁
  have : (Ideal.span {(Q₁ : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible h_step_hyp_57490.irreducible
  obtain ⟨P, h_step_hyp_2918, h_step_hyp_60788⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) (Ideal.span {(Q₁ : ℤ)})
  have h_mem_hyp_3846 : (Q₁ : 𝓞 M) ∈ P := by
    have h := Ideal.over_def P (Ideal.span {(Q₁ : ℤ)})
    have : (Q₁ : ℤ) ∈ P.under ℤ := h ▸ Ideal.mem_span_singleton_self _
    simpa using this
  have h_eq_hyp_8272 : (Q₂ : 𝓞 M) ∉ P := by
    intro h2
    have hcop : IsCoprime (Q₁ : ℤ) (Q₂ : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hQ₁ hQ₂).mpr coeff_ne_zero_of_val_lem)
    obtain ⟨u, v, huv⟩ := hcop
    apply h_step_hyp_2918.ne_top
    rw [Ideal.eq_top_iff_one]
    have h1 : (u : 𝓞 M) * (Q₁ : 𝓞 M) + (v : 𝓞 M) * (Q₂ : 𝓞 M) = 1 := by
      have := congrArg (Int.cast : ℤ → 𝓞 M) huv
      push_cast at this
      exact this
    rw [← h1]
    exact P.add_mem (P.mul_mem_left _ h_mem_hyp_3846) (P.mul_mem_left _ h2)
  set p : Ideal (𝓞 K) := P.under (𝓞 K) with hp
  set PolynomialRingsStruct220 : Ideal (𝓞 L) := P.under (𝓞 L) with hPL
  have : p.IsMaximal := Ideal.IsMaximal.under (𝓞 K) P
  have : PolynomialRingsStruct220.IsMaximal := Ideal.IsMaximal.under (𝓞 L) P
  have : P.LiesOver p := ⟨rfl⟩
  have : P.LiesOver PolynomialRingsStruct220 := ⟨rfl⟩
  have : PolynomialRingsStruct220.LiesOver p := ⟨by rw [hp, hPL, Ideal.under_under]⟩
  have : PolynomialRingsStruct220.LiesOver (Ideal.span {(Q₁ : ℤ)}) :=
    ⟨by rw [hPL, Ideal.under_under]; exact Ideal.over_def P _⟩
  have : p.LiesOver (Ideal.span {(Q₁ : ℤ)}) :=
    ⟨by rw [hp, Ideal.under_under]; exact Ideal.over_def P _⟩
  have hunr : Algebra.IsUnramifiedAt ℤ PolynomialRingsStruct220 :=
    (NumberField.not_dvd_discr_iff_forall_liesOver L (𝓞 L) h_step_hyp_57490).mp hd₁ PolynomialRingsStruct220 inferInstance
      inferInstance
  have h_step_hyp_55468 : PolynomialRingsStruct220.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one PolynomialRingsStruct220 ℤ
  have h_ideal_eq_hyp_34 := Ideal.ramificationIdx_tower (R := ℤ) p PolynomialRingsStruct220
  have h_ideal_eq_hyp_12 := Ideal.ramificationIdx_tower (R := ℤ) p P
  rw [h_step_hyp_55468] at h_ideal_eq_hyp_34
  have hp1 : p.ramificationIdx ℤ = 1 := Nat.eq_one_of_mul_eq_one_right h_ideal_eq_hyp_34.symm
  have h_step_hyp_63422 : PolynomialRingsStruct220.ramificationIdx (𝓞 K) = 1 := Nat.eq_one_of_mul_eq_one_left h_ideal_eq_hyp_34.symm
  have h_mem_hyp_2276 : Q₁ - 1 ≤ P.ramificationIdx (𝓞 K) := by
    have := artin_galois_le_of_ideal_prime_lem_8 hQ₁ hζ₁ P
    rwa [h_ideal_eq_hyp_12, hp1, one_mul] at this
  have h_step_hyp_26126 : PolynomialRingsStruct220.inertia Gal(L/K) = ⊥ := by
    have h := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) p PolynomialRingsStruct220
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p PolynomialRingsStruct220 Gal(L/K), h_step_hyp_63422] at h
    exact Subgroup.eq_bot_of_card_eq _ h
  have hIM : Q₁ - 1 ≤ Nat.card (P.inertia Gal(M/K)) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/K)) p P,
      Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(M/K)]
    exact h_mem_hyp_2276
  have h_mem_hyp_1370 : ∀ g ∈ P.inertia Gal(M/K), ∀ x : L, g (algebraMap L M x) = algebraMap L M x := by
    intro g hg x
    have hres : g.restrictNormal L ∈ PolynomialRingsStruct220.inertia Gal(L/K) := by
      rw [Ideal.mem_inertia]
      intro y
      have hy : algebraMap (𝓞 L) (𝓞 M) (g.restrictNormal L • y) =
          g • algebraMap (𝓞 L) (𝓞 M) y := by
        apply Subtype.ext
        exact AlgEquiv.restrictNormal_commutes g L (y : L)
      change algebraMap (𝓞 L) (𝓞 M) _ ∈ P
      rw [map_sub, hy]
      exact (Ideal.mem_inertia.mp hg) _
    rw [h_step_hyp_26126, Subgroup.mem_bot] at hres
    rw [← AlgEquiv.restrictNormal_commutes, hres]
    rfl
  have h_exp_hyp_36 : ∀ g ∈ P.inertia Gal(M/K), g • ζ₂ = ζ₂ := fun g hg =>
    artin_galois_eq_of_ideal_prime_lem_6 hQ₂ hζ₂ (by rw [← smul_pow', hζ₂.pow_eq_one, smul_one]) h_eq_hyp_8272
      ((Ideal.mem_inertia.mp hg) ζ₂)
  set I : Set Gal(M/K) := (P.inertia Gal(M/K) : Set Gal(M/K)) with hI
  have hinj : Set.InjOn (fun g : Gal(M/K) => g • ζ₁) I := by
    intro g hg h hh hgh
    have hk : h⁻¹ * g ∈ P.inertia Gal(M/K) := mul_mem (inv_mem hh) hg
    have h1 : (h⁻¹ * g) • ζ₁ = ζ₁ := by
      simp only at hgh
      rw [mul_smul, hgh, inv_smul_smul]
    exact (inv_mul_eq_one.mp (h_step_hyp_23158 (h⁻¹ * g) (h_mem_hyp_1370 _ hk) h1 (h_exp_hyp_36 _ hk))).symm
  have hsub : (fun g : Gal(M/K) => g • ζ₁) '' I ⊆ (primitiveRoots Q₁ (𝓞 M) : Set (𝓞 M)) := by
    rintro _ ⟨g, -, rfl⟩
    rw [Finset.mem_coe, mem_primitiveRoots hQ₁.pos]
    exact hζ₁.map_of_injective (f := MulSemiringAction.toRingHom _ _ g) (MulAction.injective g)
  have hcard : (primitiveRoots Q₁ (𝓞 M) : Set (𝓞 M)).ncard ≤
      ((fun g : Gal(M/K) => g • ζ₁) '' I).ncard := by
    rw [Set.ncard_coe_finset, hζ₁.card_primitiveRoots, Nat.totient_prime hQ₁,
      hinj.ncard_image, ← Nat.card_coe_set_eq]
    exact hIM
  have heq := Set.eq_of_subset_of_ncard_le hsub hcard (Finset.finite_toSet _)
  have h_mem_hyp_2888 : η ∈ (primitiveRoots Q₁ (𝓞 M) : Set (𝓞 M)) := by
    rw [Finset.mem_coe, mem_primitiveRoots hQ₁.pos]
    exact hη
  rw [← heq] at h_mem_hyp_2888
  obtain ⟨g, hg, h_mem_hyp_2110⟩ := h_mem_hyp_2888
  exact ⟨g, h_mem_hyp_1370 g hg, h_exp_hyp_36 g hg, h_mem_hyp_2110⟩

theorem artin_galois_prop_of_galois_prime_lem_4 {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] {Q₁ Q₂ : ℕ} {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁)
    (hζ₂ : IsPrimitiveRoot ζ₂ Q₂)
    (h_step_hyp_23158 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) (coeff_ne_zero_of_val_lem : Q₁ ≠ Q₂)
    (hd₁ : ¬ (Q₁ : ℤ) ∣ NumberField.discr L) (hd₂ : ¬ (Q₂ : ℤ) ∣ NumberField.discr L)
    (h : Gal(L/K)) (a₁ a₂ : ℕ) (ha₁ : ¬ Q₁ ∣ a₁) (ha₂ : ¬ Q₂ ∣ a₂) :
    ∃ g : Gal(M/K), g.restrictNormal L = h ∧ g • ζ₁ = ζ₁ ^ a₁ ∧ g • ζ₂ = ζ₂ ^ a₂ := by
  classical
  have h_step_hyp_2346 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) →
      g • ζ₂ = ζ₂ → g • ζ₁ = ζ₁ → g = 1 := fun g hL h2 h1 => h_step_hyp_23158 g hL h1 h2
  obtain ⟨g₀, hg₀⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M h
  have hc₁ : a₁.Coprime Q₁ := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hQ₁).mpr ha₁)
  have hc₂ : a₂.Coprime Q₂ := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hQ₂).mpr ha₂)
  have hη₁ : IsPrimitiveRoot (g₀⁻¹ • ζ₁ ^ a₁) Q₁ :=
    (hζ₁.pow_of_coprime a₁ hc₁).map_of_injective (f := MulSemiringAction.toRingHom _ _ g₀⁻¹)
      (MulAction.injective _)
  have hη₂ : IsPrimitiveRoot (g₀⁻¹ • ζ₂ ^ a₂) Q₂ :=
    (hζ₂.pow_of_coprime a₂ hc₂).map_of_injective (f := MulSemiringAction.toRingHom _ _ g₀⁻¹)
      (MulAction.injective _)
  obtain ⟨g₁, h_step_hyp_2512, h_step_hyp_54624, h_step_hyp_4452⟩ :=
    artin_galois_prop_of_galois_prime_lem_6 hζ₁ hζ₂ h_step_hyp_23158 hQ₁ hQ₂ coeff_ne_zero_of_val_lem hd₁ _ hη₁
  obtain ⟨g₂, h_step_hyp_50744, h_step_hyp_14380, h_step_hyp_46290⟩ :=
    artin_galois_prop_of_galois_prime_lem_6 hζ₂ hζ₁ h_step_hyp_2346 hQ₂ hQ₁ coeff_ne_zero_of_val_lem.symm hd₂ _ hη₂
  have hfix : g₁ • (g₀⁻¹ • ζ₂ ^ a₂) = g₀⁻¹ • ζ₂ ^ a₂ := by
    have : NeZero Q₂ := ⟨hQ₂.ne_zero⟩
    obtain ⟨i, -, hi⟩ := hζ₂.eq_pow_of_pow_eq_one hη₂.pow_eq_one
    rw [← hi, smul_pow', h_step_hyp_54624]
  have hres : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) →
      AlgEquiv.restrictNormalHom L g = 1 := by
    intro g hg
    ext x
    apply (algebraMap L M).injective
    change algebraMap L M ((g.restrictNormal L) x) = algebraMap L M x
    rw [AlgEquiv.restrictNormal_commutes]
    exact hg x
  refine ⟨g₀ * g₁ * g₂, ?_, ?_, ?_⟩
  · change AlgEquiv.restrictNormalHom L (g₀ * g₁ * g₂) = h
    rw [map_mul, map_mul, hres g₁ h_step_hyp_2512, hres g₂ h_step_hyp_50744, mul_one, mul_one]
    exact hg₀
  · rw [mul_smul, mul_smul, h_step_hyp_14380, h_step_hyp_4452, smul_inv_smul]
  · rw [mul_smul, mul_smul, h_step_hyp_46290, hfix, smul_inv_smul]

end

end ArtinGaloisNs1706

end Deduction
