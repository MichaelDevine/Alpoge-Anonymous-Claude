import Mathlib
import Proofs.AbelianHeights.FAbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open NumberField IsDedekindDomain

namespace AbelianHeightsNs446.F.ArtinGaloisAbsNs

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_of_ideal_lem_76 (artinGaloisDef_144 : IntermediateField ℚ L)
    (P : Ideal (𝓞 artinGaloisDef_144)) [P.IsMaximal] (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver P]
    (h : ∀ τ ∈ Ideal.inertia Gal(L/ℚ) Q, ∀ x ∈ artinGaloisDef_144, τ x = x) :
    P.ramificationIdx ℤ = 1 := by
  let H := _root_.fixingSubgroup Gal(L/ℚ) (artinGaloisDef_144 : Set L)
  have : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) := IsGaloisGroup.of_isFractionRing Gal(L/ℚ) ℤ (𝓞 L) ℚ L
  have : IsGaloisGroup H (𝓞 artinGaloisDef_144) (𝓞 L) := IsGaloisGroup.of_isFractionRing H (𝓞 artinGaloisDef_144) (𝓞 L) artinGaloisDef_144 L
  have hle : Ideal.inertia Gal(L/ℚ) Q ≤ H := fun τ hτ =>
    (mem_fixingSubgroup_iff _).2 (fun y hy => h τ hτ y hy)
  have : PerfectField (Q.under ℤ).ResidueField := inferInstance
  have : PerfectField P.ResidueField := inferInstance
  have e1 : Nat.card (Ideal.inertia Gal(L/ℚ) Q) = Q.ramificationIdx ℤ := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (Q.under ℤ) Q,
      Ideal.ramificationIdxIn_eq_ramificationIdx (Q.under ℤ) Q Gal(L/ℚ)]
  have e2 : Nat.card (Ideal.inertia H Q) = Q.ramificationIdx (𝓞 artinGaloisDef_144) := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn P Q, Ideal.ramificationIdxIn_eq_ramificationIdx P Q H]
  have matrix_linear_eq_lem_9940 : Nat.card (Ideal.inertia H Q) = Nat.card (Ideal.inertia Gal(L/ℚ) Q) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have ht := Ideal.ramificationIdx_tower (R := ℤ) P Q
  have hpos : 0 < Q.ramificationIdx (𝓞 artinGaloisDef_144) := Ideal.ramificationIdx_pos Q (𝓞 artinGaloisDef_144)
  rw [← e1, ← matrix_linear_eq_lem_9940, e2] at ht
  have := ht
  nlinarith [Ideal.ramificationIdx_pos P ℤ]


theorem ideal_exists_of_discr_prime_lem (μ : L) (p : ℕ) (hp : p.Prime)
    (hd : (p : ℤ) ∣ discr (IntermediateField.adjoin ℚ {μ})) :
    ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ (p : 𝓞 L) ∈ Q ∧
      ∃ τ ∈ Ideal.inertia Gal(L/ℚ) Q, τ μ ≠ μ := by
  set artinGaloisDef_144 := IntermediateField.adjoin ℚ {μ}
  have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnot : ¬ ∀ (P : Ideal (𝓞 artinGaloisDef_144)) (_ : P.IsPrime), ((p : ℤ) : 𝓞 artinGaloisDef_144) ∈ P →
      Algebra.IsUnramifiedAt ℤ P := fun core_arithmetic_eq_lem_7230 => (not_dvd_discr_iff_forall_mem artinGaloisDef_144 (𝓞 artinGaloisDef_144) hp').2 core_arithmetic_eq_lem_7230 hd
  simp only [not_forall] at hnot
  obtain ⟨P, hPp, hpP, h_sum_eq_zero_hyp⟩ := hnot
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpP
    have : ((p : ℤ) : 𝓞 artinGaloisDef_144) ≠ 0 := by
      exact_mod_cast hp.ne_zero
    exact this hpP
  have : P.IsMaximal := hPp.isMaximal hP0
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  refine ⟨Q, h_eq_hyp_5318, ?_, ?_⟩
  · have h1 : ((p : ℤ) : 𝓞 artinGaloisDef_144) ∈ Q.under (𝓞 artinGaloisDef_144) := hQ.over ▸ hpP
    rw [Ideal.under, Ideal.mem_comap, map_intCast] at h1
    exact_mod_cast h1
  · by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    apply h_sum_eq_zero_hyp
    rw [← Ideal.ramificationIdx_eq_one_iff]
    apply artin_galois_eq_of_ideal_lem_76 artinGaloisDef_144 P Q
    intro τ hτ x hx
    have hmem : μ ∈ IntermediateField.fixedField (Subgroup.zpowers τ) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hst : τ ∈ MulAction.stabilizer Gal(L/ℚ) μ := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
        exact hno τ hτ
      have := (MulAction.stabilizer Gal(L/ℚ) μ).zpow_mem hst n
      rwa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    have := (IntermediateField.adjoin_simple_le_iff.2 hmem) hx
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this τ (Subgroup.mem_zpowers τ)


section Abs

variable {L : Type} [Field L] [NumberField L]

theorem ideal_iff_of_prime_spectrum_lem_2 (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (r : L) < 1 ↔ r ∈ w.asIdeal :=
  w.adicAbv_coe_lt_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem ideal_iff_of_prime_spectrum_lem_12 (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (r : L) = 1 ↔ r ∉ w.asIdeal :=
  w.adicAbv_coe_eq_one_iff (K := L) (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w) r

theorem val_iff_of_prime_spectrum_lem_8 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    Core.primeSpectrumPrimeSpectrumDef_4 w x ≤ 1 ↔ w.valuation L x ≤ 1 := by
  rw [Core.primeSpectrumPrimeSpectrumDef_4, NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)

theorem abelian_heights_eq_of_prime_spectrum_lem_32 (w : HeightOneSpectrum (𝓞 L)) (x y : L) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (x * y) = Core.primeSpectrumPrimeSpectrumDef_4 w x * Core.primeSpectrumPrimeSpectrumDef_4 w y := map_mul _ _ _

theorem artin_galois_lt_of_prime_spectrum_ideal_lem (w : HeightOneSpectrum (𝓞 L)) (σ : Gal(L/ℚ))
    (hσ : σ ∈ Ideal.inertia Gal(L/ℚ) w.asIdeal) (a : L) (ha : Core.primeSpectrumPrimeSpectrumDef_4 w a ≤ 1) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (σ a - a) < 1 := by
  have core_arithmetic_eq_lem_15176 : w.valuation L a ≤ 1 := (val_iff_of_prime_spectrum_lem_8 w a).1 ha
  obtain ⟨n, d, hnd⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer (v := w) (x := a) core_arithmetic_eq_lem_15176
  have core_arithmetic_prop_lem_2620 : ∀ x : 𝓞 L, σ • x - x ∈ w.asIdeal := hσ
  have hd : (d : 𝓞 L) ∉ w.asIdeal := d.prop
  have artin_galois_eq_lem_3870 : σ • (d : 𝓞 L) ∉ w.asIdeal := by
    intro h
    apply hd
    have := w.asIdeal.sub_mem h (core_arithmetic_prop_lem_2620 d)
    simpa using this
  have hnum : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) ∈ w.asIdeal := by
    have e : (σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) =
        (σ • n - n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L) - d) := by ring
    rw [e]
    exact w.asIdeal.sub_mem (w.asIdeal.mul_mem_right _ (core_arithmetic_prop_lem_2620 n)) (w.asIdeal.mul_mem_left _ (core_arithmetic_prop_lem_2620 d))
  have h_step_hyp_410 : a * ((d : 𝓞 L) : L) = ((n : 𝓞 L) : L) := hnd
  have hsnd : σ a * σ ((d : 𝓞 L) : L) = σ ((n : 𝓞 L) : L) := by
    rw [← map_mul, h_step_hyp_410]
  have key : (σ a - a) * (((σ • (d : 𝓞 L) : 𝓞 L) : L) * ((d : 𝓞 L) : L)) =
      (((σ • n) * (d : 𝓞 L) - n * (σ • (d : 𝓞 L)) : 𝓞 L) : L) := by
    push_cast
    simp only [AlgEquiv.smul_def]
    linear_combination ((d : 𝓞 L) : L) * hsnd - σ ((d : 𝓞 L) : L) * h_step_hyp_410
  have h1 := congrArg (Core.primeSpectrumPrimeSpectrumDef_4 w) key
  rw [abelian_heights_eq_of_prime_spectrum_lem_32, abelian_heights_eq_of_prime_spectrum_lem_32, (ideal_iff_of_prime_spectrum_lem_12 w _).2 artin_galois_eq_lem_3870, (ideal_iff_of_prime_spectrum_lem_12 w _).2 hd,
    mul_one, mul_one] at h1
  rw [h1]
  exact (ideal_iff_of_prime_spectrum_lem_2 w _).2 hnum

end Abs

theorem discr_dvd_lem_2 {E : Type} [Field E] [NumberField E] (lam : E) {L : Type} [Field L]
    [NumberField L] (ι : E →+* L) (p : ℤ) (h : p ∣ discr (artinGaloisDef_174 lam)) :
    p ∣ discr (IntermediateField.adjoin ℚ {ι lam}) := by
  have heq : IntermediateField.map ι.toRatAlgHom (artinGaloisDef_174 lam) = IntermediateField.adjoin ℚ {ι lam} := by
    rw [artinGaloisDef_174, IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have e : artinGaloisDef_174 lam ≃ₐ[ℚ] IntermediateField.adjoin ℚ {ι lam} :=
    ((artinGaloisDef_174 lam).equivMap ι.toRatAlgHom).trans (IntermediateField.equivOfEq heq)
  rwa [← discr_eq_discr_of_algEquiv _ e]

end AbelianHeightsNs446.F.ArtinGaloisAbsNs

namespace AbelianHeightsNs446.F

open NumberField IsDedekindDomain

theorem artin_galois_eq_lem_2232 : PrimeSpectrumGaloisIdealStruct := by
  intro E _ _ lam L _ _ _ ι p hp hp2 hdvd
  have hd' := ArtinGaloisAbsNs.discr_dvd_lem_2 lam ι (p : ℤ) hdvd
  by_cases h1 : ∃ v : HeightOneSpectrum (𝓞 L), (p : 𝓞 L) ∈ v.asIdeal ∧
      (Core.primeSpectrumPrimeSpectrumDef_4 v (ι lam) ≠ 1 ∨ Core.primeSpectrumPrimeSpectrumDef_4 v (1 - ι lam) ≠ 1)
  · exact Or.inl h1
  right
  simp only [not_exists, not_and, not_or, not_not] at h1
  obtain ⟨Q, h_eq_hyp_5318, hpQ, τ, hτ, coeff_ne_zero_of_val_lem⟩ := ArtinGaloisAbsNs.ideal_exists_of_discr_prime_lem (ι lam) p hp hd'
  have hp0 : (p : 𝓞 L) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h_ne_zero_hyp_604 : Q ≠ ⊥ := fun h => hp0 (by rw [h, Ideal.mem_bot] at hpQ; exact hpQ)
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, h_eq_hyp_5318.isPrime, h_ne_zero_hyp_604⟩
  have h2 : Core.primeSpectrumPrimeSpectrumDef_4 w (2 : L) = 1 := by
    have e2 : ((2 : 𝓞 L) : L) = (2 : L) := rfl
    rw [← e2, ArtinGaloisAbsNs.ideal_iff_of_prime_spectrum_lem_12]
    intro h_le_hyp_4116
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hpk : ((p : ℕ) : 𝓞 L) = 2 * (k : 𝓞 L) + 1 := by rw [hk]; push_cast; ring
    have h_le_hyp_656 : (1 : 𝓞 L) ∈ Q := by
      have := Q.sub_mem hpQ (Q.mul_mem_right (k : 𝓞 L) h_le_hyp_4116)
      rwa [hpk, add_sub_cancel_left] at this
    exact h_eq_hyp_5318.ne_top ((Ideal.eq_top_iff_one Q).2 h_le_hyp_656)
  refine ⟨τ.toRingEquiv, coeff_ne_zero_of_val_lem, w, hpQ, ⟨h2, (h1 w hpQ).1, (h1 w hpQ).2, ?_⟩, fun a ha => ?_⟩
  · exact ArtinGaloisAbsNs.artin_galois_lt_of_prime_spectrum_ideal_lem w τ hτ (ι lam) (h1 w hpQ).1.le
  · exact ArtinGaloisAbsNs.artin_galois_lt_of_prime_spectrum_ideal_lem w τ hτ a ha

end AbelianHeightsNs446.F
