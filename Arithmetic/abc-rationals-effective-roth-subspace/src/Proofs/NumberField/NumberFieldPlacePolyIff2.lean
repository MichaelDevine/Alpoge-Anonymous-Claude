import Proofs.NumberField.NumberFieldPlacePoly39
import Mathlib.RingTheory.Algebraic.Denominator

section

noncomputable section

namespace aux_sym_4781.AuxNs2405.AuxNs320

open NumberField IsDedekindDomain Polynomial

variable {F : Type} [Field F] [NumberField F]

theorem place_alg_hom_iff_lem (v : HeightOneSpectrum (𝓞 F)) (a : 𝓞 F) :
    FinitePlace.mk v (algebraMap (𝓞 F) F a) < 1 ↔ a ∈ v.asIdeal := by
  rw [FinitePlace.mk_apply]
  exact FinitePlace.norm_lt_one_iff_mem F v a

theorem aux_le_lem_8623 (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem of_place_lem_7 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F u fun v => by
    have h := hu (FinitePlace.mk v)
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
    exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem aux_sym_10893 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using aux_le_lem_8623 w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem aux_eq_lem_152 (w : FinitePlace F) {q c : ℕ} (hq : q.Prime) (hc : ¬ q ∣ c)
    (hw : w (q : F) < 1) :
    w (c : F) = 1 := by
  refine le_antisymm (aux_sym_10893 w c) (not_lt.1 fun h => ?_)
  have mem : ∀ n : ℕ, w (n : F) < 1 → (n : 𝓞 F) ∈ (FinitePlace.maximalIdeal w).asIdeal :=
      fun n hn =>
    (place_alg_hom_iff_lem _ _).1 (by rwa [FinitePlace.mk_maximalIdeal, map_natCast])
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hc)).map
    (Int.castRingHom (𝓞 F))
  simp only [eq_intCast, Int.cast_natCast] at hab
  refine (FinitePlace.maximalIdeal w).isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  rw [← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (mem q hw)) (Ideal.mul_mem_left _ _ (mem c h))

theorem exists_of_place_prime_lem {q : ℕ} (hq : q.Prime) {u : F} (hu : IsIntegral ℤ u)
    (hw : ∀ w : FinitePlace F, w (q : F) < 1 → w u < 1) : ∃ k : ℕ,
        IsIntegral ℤ (u ^ (k + 1) / q) := by
  let a : 𝓞 F := ⟨u, hu⟩
  have ha : algebraMap (𝓞 F) F a = u := rfl
  have h_step_3470 : a ∈ (Ideal.span {(q : 𝓞 F)}).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro J ⟨aux_sym_5952, h_step_15218⟩
    have aux_sym_2439 : (q : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
    have h_step_35628 : J ≠ ⊥ := fun h => aux_sym_2439 (by simpa [h] using aux_sym_5952 (Ideal.mem_span_singleton_self _))
    let v : HeightOneSpectrum (𝓞 F) := ⟨J, h_step_15218, h_step_35628⟩
    have hqv : FinitePlace.mk v (q : F) < 1 := by
      rw [← map_natCast (algebraMap (𝓞 F) F), place_alg_hom_iff_lem]
      exact aux_sym_5952 (Ideal.mem_span_singleton_self _)
    have := hw _ hqv
    rw [← ha] at this
    exact (place_alg_hom_iff_lem v a).1 this
  obtain ⟨n, hn⟩ := h_step_3470
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hn
  have hb' := congrArg (algebraMap (𝓞 F) F) hb
  simp only [map_mul, map_pow, map_natCast, ha] at hb'
  have aux_sym_2439 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  refine ⟨n, ?_⟩
  have heq : u ^ (n + 1) / q = u * algebraMap (𝓞 F) F b := by
    rw [div_eq_iff aux_sym_2439, pow_succ, ← hb']
    ring
  rw [heq]
  exact hu.mul (RingOfIntegers.isIntegral_coe b)

theorem aeval_of_complex_lem_2 (τ : F →+* ℂ) (x : F) (R : ℚ[X]) : aeval (τ x) R = τ (aeval x R) :=
  aeval_algHom_apply τ.toRatAlgHom x R

omit [NumberField F] in
theorem iff_of_ring_hom_complex_lem_9 (τ : F →+* ℂ) (u : F) : IsIntegral ℤ (τ u) ↔ IsIntegral ℤ u :=
  isIntegral_algHom_iff τ.toIntAlgHom τ.injective

end aux_sym_4781.AuxNs2405.AuxNs320

namespace aux_sym_4781.AuxNs2405

open NumberField Polynomial AuxNs2405.AuxNs320

theorem aux_lem_10830 : numberFieldPlacePolyDef_10 := by
  intro F _ _ τ m q x R h_step_3470 hq hqm hw
  have aux_sym_2439 : (q : F) ≠ 0 := Nat.cast_ne_zero.2 hq.ne_zero
  have halg : IsAlgebraic ℤ ((q : F) * aeval x R) :=
    IsFractionRing.isAlgebraic_iff ℤ ℚ F |>.mpr (.of_finite ℚ _)
  obtain ⟨e, c, hqc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd halg.natDenominator_ne_zero q
      hq.ne_one
  have h_step_51091 := Algebra.isIntegral_natDenominator_smul ((q : F) * aeval x R)
  rw [nsmul_eq_mul, hD] at h_step_51091
  push_cast at h_step_51091
  have hc : IsIntegral ℤ ((c : F) * ((q : F) * aeval x R)) :=
      of_place_lem_7 fun w => by
    by_cases hwq : w (q : F) < 1
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg w _) (aux_sym_10893 w c)).trans (hw w hwq).le
    · have h1 : w (q : F) = 1 := le_antisymm (aux_sym_10893 w q) (not_lt.1 hwq)
      have := aux_le_lem_8623 w h_step_51091
      simpa [map_mul, map_pow, h1] using this
  obtain ⟨k, hk⟩ := exists_of_place_prime_lem hq hc fun w hwq => by
    rw [map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg w _) (aux_sym_10893 w c)).trans_lt (hw w hwq)
  have hR : aeval (τ x) (C ((c : ℚ) * q) * R) = τ ((c : F) * ((q : F) * aeval x R)) := by
    rw [aeval_of_complex_lem_2]
    simp [mul_assoc]
  have hτ : IsIntegral ℤ (aeval (τ x) (C ((c : ℚ) * q) * R) ^ (k + 1) / q) := by
    rw [hR, ← map_pow, ← map_natCast τ q, ← map_div₀, iff_of_ring_hom_complex_lem_9]
    exact hk
  have h_step_52055 := h_step_3470 (C ((c : ℚ) * q) * R) q k hq hqm hτ
  rw [hR, ← map_natCast τ q, ← map_div₀, iff_of_ring_hom_complex_lem_9,
    show (c : F) * ((q : F) * aeval x R) / q = c * aeval x R by field_simp] at h_step_52055
  intro w hwq
  have := aux_le_lem_8623 w h_step_52055
  rwa [map_mul, AuxNs320.aux_eq_lem_152 w hq hqc hwq, one_mul] at this

end aux_sym_4781.AuxNs2405
