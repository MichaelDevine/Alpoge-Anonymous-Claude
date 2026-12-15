import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ArtinGaloisNs1876

private lemma mvpoly_poly_eq_lem_112 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {D : F} (hD : D ≠ 0) :
    ∃ k : ℤ, w D = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).mpr hD)]
  exact ⟨_, by rw [NNReal.coe_zpow]; rfl⟩

private lemma artin_galois_eq_of_fin_place_lem_4 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (core_arithmetic_eq_lem_15176 : v ∈ MatrixLinearNs110.InjSurjStruct E {w}) (D : F) :
    v (algebraMap F E D) = w D ^ (v.maximalIdeal.asIdeal.ramificationIdx (𝓞 F) *
      v.maximalIdeal.asIdeal.inertiaDeg (𝓞 F)) := by
  obtain ⟨w', hw', hvw⟩ := core_arithmetic_eq_lem_15176
  rw [Set.mem_singleton_iff] at hw'
  subst hw'
  have : v.maximalIdeal.asIdeal.LiesOver w'.maximalIdeal.asIdeal := ⟨hvw.symm⟩
  have h := FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap w'.maximalIdeal v.maximalIdeal D
  have e1 : FinitePlace.equivHeightOneSpectrum.symm v.maximalIdeal = v := by
    rw [Equiv.symm_apply_eq]; rfl
  have e2 : FinitePlace.equivHeightOneSpectrum.symm w'.maximalIdeal = w' := by
    rw [Equiv.symm_apply_eq]; rfl
  rw [e1, e2] at h
  exact h


theorem finrank_log_mem_of_fin_place_lem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (D : F) :
    ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, Real.log (v (algebraMap F E D)) = finrank F E * Real.log (w D) := by
  set p := w.maximalIdeal.asIdeal
  let h : Ideal (𝓞 E) → ℝ := fun q => ((q.ramificationIdx (𝓞 F) * q.inertiaDeg (𝓞 F) : ℕ) : ℝ) * Real.log (w D)
  have core_arithmetic_prop_lem_2390 : ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, Real.log (v (algebraMap F E D)) =
      ∑ᶠ q ∈ p.primesOver (𝓞 E), h q := by
    refine finsum_mem_eq_of_bijOn (fun v : FinitePlace E => v.maximalIdeal.asIdeal) ⟨?_, ?_, ?_⟩ ?_
    · intro v core_arithmetic_eq_lem_15176
      obtain ⟨w', hw', hvw⟩ := core_arithmetic_eq_lem_15176
      rw [Set.mem_singleton_iff] at hw'
      subst hw'
      exact ⟨v.maximalIdeal.isPrime, ⟨hvw.symm⟩⟩
    · intro v₁ _ v₂ _ h12
      exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext h12)
    · intro q hq
      obtain ⟨hqp, h_step_hyp_20832⟩ := hq
      have coeff_ne_zero_of_val_lem : q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.maximalIdeal.ne_bot q
      refine ⟨FinitePlace.mk ⟨q, hqp, coeff_ne_zero_of_val_lem⟩, ?_, ?_⟩
      · refine ⟨w, rfl, ?_⟩
        rw [FinitePlace.maximalIdeal_mk]
        exact h_step_hyp_20832.over.symm
      · simp [FinitePlace.maximalIdeal_mk]
    · intro v core_arithmetic_eq_lem_15176
      rw [artin_galois_eq_of_fin_place_lem_4 w v core_arithmetic_eq_lem_15176 D, Real.log_pow]
  rw [core_arithmetic_prop_lem_2390, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
  simp only [h, ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum]
  have := Ideal.sum_ramification_inertia_eq_finrank p (𝓞 E)
  rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E]
  exact_mod_cast this

private lemma ideal_norm_ideal_lt_of_fin_place_lem {F : Type} [Field F] [NumberField F] (w : FinitePlace F) :
    (1 : ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal

theorem ideal_norm_ideal_le_of_fin_place_lem_44 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (D : F) (hD : D ≠ 0)
    (h : w D < 1) : Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w D) := by
  obtain ⟨k, hk⟩ := mvpoly_poly_eq_lem_112 w hD
  have hN := ideal_norm_ideal_lt_of_fin_place_lem w
  rw [hk] at h ⊢
  have hk' : k < 0 := by
    by_contra hc
    push Not at hc
    exact absurd h (not_lt.mpr (one_le_zpow₀ hN.le hc))
  rw [Real.log_zpow]
  have schemes_curves_mem_lem_272 : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  have hl : 0 < Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_pos hN
  nlinarith

theorem ideal_norm_ideal_le_of_fin_place_lem_8 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (s t : F) (hs0 : s ≠ 0)
    (matrix_linear_exists_lem_1318 : t ≠ 0) (hs : w s < 1) (ht : w t < 1) :
    2 * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (s * t)) := by
  have h1 := ideal_norm_ideal_le_of_fin_place_lem_44 w s hs0 hs
  have h2 := ideal_norm_ideal_le_of_fin_place_lem_44 w t matrix_linear_exists_lem_1318 ht
  have hs' : w s ≠ 0 := (FinitePlace.pos_iff.mpr hs0).ne'
  have ht' : w t ≠ 0 := (FinitePlace.pos_iff.mpr matrix_linear_exists_lem_1318).ne'
  rw [map_mul, Real.log_mul hs' ht']
  linarith

private lemma finrank_coeff_nat_deg_eq_zero_lem_2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (k : ℕ) :
    w (k : F) ≤ 1 := by
  have := FinitePlace.norm_le_one (K := F) w.maximalIdeal (k : 𝓞 F)
  rw [FinitePlace.norm_embedding_eq] at this
  simpa using this

theorem fin_place_finrank_log_ne_lem {F : Type} [Field F] [NumberField F] (k : ℕ) (hk : 0 < k) :
    primeSum {w : FinitePlace F | w (k : F) ≠ 1} ≤ finrank ℚ F * Real.log k := by
  have core_arithmetic_exists_lem_758 : (k : F) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hfin : (Function.mulSupport fun w : FinitePlace F => w (k : F)).Finite :=
    FinitePlace.hasFiniteMulSupport (K := F) core_arithmetic_exists_lem_758
  set T := hfin.toFinset
  have hmem : ∀ w, w ∈ T ↔ w (k : F) ≠ 1 := by
    intro w; simp [T, Set.Finite.mem_toFinset, Function.mem_mulSupport]
  have hST : {w : FinitePlace F | w (k : F) ≠ 1} = (T : Set (FinitePlace F)) := by
    ext w; simp [hmem]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ w ∈ T, w (k : F) = ((|Algebra.norm ℚ (k : F)|⁻¹ : ℚ) : ℝ) := by
    rw [← FinitePlace.prod_eq_inv_abs_norm core_arithmetic_exists_lem_758]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro w hw; exact (hmem w).mpr hw
  have hnorm : Algebra.norm ℚ (k : F) = (k : ℚ) ^ finrank ℚ F := by
    rw [show (k : F) = algebraMap ℚ F k by simp, Algebra.norm_algebraMap]
  have diff_on_diff_exists_lem_8 : ∑ w ∈ T, Real.log (w (k : F)) = -(finrank ℚ F * Real.log k) := by
    rw [← Real.log_prod (fun w _ => (FinitePlace.pos_iff.mpr core_arithmetic_exists_lem_758).ne'), mvpoly_poly_tot_deg_le_lem_206, hnorm]
    push_cast
    rw [abs_of_nonneg (by positivity), Real.log_inv, Real.log_pow]
  unfold primeSum
  rw [hST, finsum_mem_coe_finset]
  have : ∀ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ -Real.log (w (k : F)) := by
    intro w hw
    refine ideal_norm_ideal_le_of_fin_place_lem_44 w _ core_arithmetic_exists_lem_758 (lt_of_le_of_ne (finrank_coeff_nat_deg_eq_zero_lem_2 w k) ?_)
    exact (hmem w).mp hw
  calc ∑ w ∈ T, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
      ≤ ∑ w ∈ T, -Real.log (w (k : F)) := Finset.sum_le_sum this
    _ = finrank ℚ F * Real.log k := by rw [Finset.sum_neg_distrib, diff_on_diff_exists_lem_8, neg_neg]

private lemma artin_galois_eq_of_fin_place_lem_14 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {w₁ w₂ : FinitePlace F} {v : FinitePlace E} (h₁ : v ∈ MatrixLinearNs110.InjSurjStruct E {w₁})
    (h₂ : v ∈ MatrixLinearNs110.InjSurjStruct E {w₂}) : w₁ = w₂ := by
  obtain ⟨a, ha, h1⟩ := h₁
  obtain ⟨b, hb, h2⟩ := h₂
  rw [Set.mem_singleton_iff] at ha hb
  subst ha
  subst hb
  exact FinitePlace.maximalIdeal_injective (IsDedekindDomain.HeightOneSpectrum.ext (h1.symm.trans h2))

theorem fin_place_sum_mem_of_supp_lem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (schemes_curves_eq_of_inj_coeff_lem : MatrixLinearNs110.FinPlaceInjStruct4) (f : FinitePlace E → ℝ) (hf : (Function.support f).Finite) :
    ∑ᶠ v, f v = ∑ᶠ w : FinitePlace F, ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, f v := by
  classical
  have hex : ∀ v : FinitePlace E, ∃ w : FinitePlace F, v ∈ MatrixLinearNs110.InjSurjStruct E {w} := by
    intro v
    have core_arithmetic_eq_lem_15176 : v ∈ MatrixLinearNs110.InjSurjStruct E (Set.univ : Set (FinitePlace F)) := by
      rw [(schemes_curves_eq_of_inj_coeff_lem.2.2.1 F E).1]; trivial
    obtain ⟨w, -, hw⟩ := core_arithmetic_eq_lem_15176
    exact ⟨w, w, rfl, hw⟩
  choose π hπ using hex
  have h_step_hyp_28640 : ∀ w, MatrixLinearNs110.InjSurjStruct E {w} = {v | π v = w} := by
    intro w; ext v; constructor
    · intro core_arithmetic_eq_lem_15176; exact artin_galois_eq_of_fin_place_lem_14 (hπ v) core_arithmetic_eq_lem_15176
    · intro core_arithmetic_eq_lem_15176
      simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176
      rw [← core_arithmetic_eq_lem_15176]; exact hπ v
  set T := hf.toFinset
  have hsub : Function.support f ⊆ (T : Set (FinitePlace E)) := by
    intro v core_arithmetic_eq_lem_15176; simpa [T] using core_arithmetic_eq_lem_15176
  have hinner : ∀ w, ∑ᶠ v ∈ MatrixLinearNs110.InjSurjStruct E {w}, f v = ∑ v ∈ T with π v = w, f v := by
    intro w
    rw [h_step_hyp_28640 w, finsum_mem_def, finsum_eq_sum_of_support_subset _ (s := T), Finset.sum_filter]
    · rfl
    · intro v core_arithmetic_eq_lem_15176
      refine hsub fun h0 => core_arithmetic_eq_lem_15176 ?_
      simp [Set.indicator_apply, h0]
  simp_rw [hinner]
  rw [finsum_eq_sum_of_support_subset _ (s := T.image π), finsum_eq_sum_of_support_subset f hsub]
  · convert (Finset.sum_fiberwise_of_maps_to (fun v core_arithmetic_eq_lem_15176 => Finset.mem_image_of_mem π core_arithmetic_eq_lem_15176) (f := f)).symm
  · intro w hw
    by_contra hn
    apply hw
    refine Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => ?_
    rw [Finset.mem_filter] at core_arithmetic_eq_lem_15176
    exact absurd (core_arithmetic_eq_lem_15176.2 ▸ Finset.mem_image_of_mem π core_arithmetic_eq_lem_15176.1) hn

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ArtinGaloisNs1876
