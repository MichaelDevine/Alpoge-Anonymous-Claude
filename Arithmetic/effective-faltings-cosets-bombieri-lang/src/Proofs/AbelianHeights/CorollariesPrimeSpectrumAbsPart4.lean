module
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain AbcStatement Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

omit [NumberField F] in
private theorem prime_spectrum_abs_mem_lem (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  have mvpoly_poly_coeff_eq_lem_106 : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≠ ⊥ := by
    rw [Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact v.ne_bot
  refine (Ideal.finite_factors mvpoly_poly_coeff_eq_lem_106).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq] at hw ⊢
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hw]

omit [NumberField F] in
private theorem abs_finite_lem_12 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite := by
  refine (S.finite_toSet.biUnion fun v _ => prime_spectrum_abs_mem_lem (L := L) v).subset fun w hw => ?_
  obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := hw
  exact Set.mem_biUnion core_arithmetic_eq_lem_15176 h

private noncomputable def sum_eq_lem_44 (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 F) where
  asIdeal := w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := Ideal.IsIntegral.under_ne_bot (𝓞 F) w.ne_bot

private theorem val_eq_lem_216 (w : HeightOneSpectrum (𝓞 L)) (x : F) :
    w.valuation L (algebraMap F L x) =
      (sum_eq_lem_44 (F := F) w).valuation F x ^ (sum_eq_lem_44 (F := F) w).asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver (sum_eq_lem_44 (F := F) w).asIdeal := ⟨rfl⟩
  exact (HeightOneSpectrum.valuation_liesOver L (sum_eq_lem_44 w) w x).symm

private theorem ideal_norm_ideal_finrank_le_lem_10 (T : Finset (HeightOneSpectrum (𝓞 L)))
    (v : HeightOneSpectrum (𝓞 F))
    (hT : ∀ w ∈ T, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal) :
    ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  classical
  have hdvd : ∏ w ∈ T, w.asIdeal ∣ v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) := by
    rw [← Finset.prod_image (f := fun I => I) fun a _ b _ h => HeightOneSpectrum.ext h]
    refine Finset.prod_primes_dvd _ ?_ ?_
    · simp only [Finset.mem_image]
      rintro _ ⟨w, -, rfl⟩
      exact w.prime
    · simp only [Finset.mem_image]
      rintro _ ⟨w, hw, rfl⟩
      rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, hT w hw]
  have hpos : ∀ w ∈ T, (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w _ => by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr w.ne_bot)
  have hle : ∏ w ∈ T, Ideal.absNorm w.asIdeal ≤ Ideal.absNorm v.asIdeal ^ finrank F L := by
    refine Nat.le_of_dvd
      (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)) _) ?_
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
    rwa [map_prod, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at this
  rw [← Real.log_prod fun w hw => (hpos w hw).ne', ← Real.log_pow]
  exact Real.log_le_log (Finset.prod_pos hpos) (by exact_mod_cast hle)

open Classical in
noncomputable def primeSpectrumPrimeSpectrumDef_6 (L : Type) [Field L] [NumberField L] [Algebra F L]
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Finset (HeightOneSpectrum (𝓞 L)) :=
  if h : {w : HeightOneSpectrum (𝓞 L) |
      ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal}.Finite then h.toFinset else ∅

omit [NumberField F] in
theorem ideal_iff_of_prime_spectrum_lem_8 {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)} :
    w ∈ primeSpectrumPrimeSpectrumDef_6 L S ↔ ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal := by
  simp [primeSpectrumPrimeSpectrumDef_6, abs_finite_lem_12 S]

omit [NumberField F] in
private theorem abelian_heights_prop_of_prime_spectrum_lem_18 {S : Finset (HeightOneSpectrum (𝓞 F))} {w : HeightOneSpectrum (𝓞 L)}
    (hw : w ∉ primeSpectrumPrimeSpectrumDef_6 L S) : sum_eq_lem_44 w ∉ S :=
  fun h => hw (ideal_iff_of_prime_spectrum_lem_8.mpr ⟨sum_eq_lem_44 w, h, rfl⟩)

theorem abelian_heights_le_of_prime_spectrum_lem_12 (S : Finset (HeightOneSpectrum (𝓞 F))) :
    primeSpectrumIdealNormIdealDef_10 (primeSpectrumPrimeSpectrumDef_6 L S) ≤ primeSpectrumIdealNormIdealDef_10 S := by
  classical
  have key : ∑ w ∈ primeSpectrumPrimeSpectrumDef_6 L S, Real.log (Ideal.absNorm w.asIdeal : ℝ) ≤
      finrank F L * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    have hmaps : ∀ w ∈ primeSpectrumPrimeSpectrumDef_6 L S,
        w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) ∈ S.image (·.asIdeal) := by
      intro w hw
      obtain ⟨v, core_arithmetic_eq_lem_15176, h⟩ := ideal_iff_of_prime_spectrum_lem_8.mp hw
      exact Finset.mem_image.mpr ⟨v, core_arithmetic_eq_lem_15176, h.symm⟩
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to hmaps,
      Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h]
    exact Finset.sum_le_sum fun v _ =>
      ideal_norm_ideal_finrank_le_lem_10 _ v fun w hw => (Finset.mem_filter.mp hw).2
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have prop_fld_480 : (0 : ℝ) < finrank F L := by exact_mod_cast finrank_pos
  have hL : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    rw [← finrank_mul_finrank ℚ F L]
    push_cast
    rfl
  unfold primeSpectrumIdealNormIdealDef_10
  rw [hL, div_le_div_iff₀ (mul_pos hF prop_fld_480) hF]
  nlinarith [key]

theorem WittSubspaceNs1100.abelian_heights_prop_of_prime_spectrum_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : WittSubspaceNs1100 S x) : WittSubspaceNs1100 (primeSpectrumPrimeSpectrumDef_6 L S) (algebraMap F L x) := by
  intro w hw
  rw [val_eq_lem_216]
  exact pow_le_one₀ zero_le (h _ (abelian_heights_prop_of_prime_spectrum_lem_18 hw))

theorem AbelianHeightsNs324.abelian_heights_prop_of_prime_spectrum_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {x : F}
    (h : AbelianHeightsNs324 S x) : AbelianHeightsNs324 (primeSpectrumPrimeSpectrumDef_6 L S) (algebraMap F L x) := by
  refine ⟨(map_ne_zero _).mpr h.1, fun w hw => ?_⟩
  rw [val_eq_lem_216, h.2 _ (abelian_heights_prop_of_prime_spectrum_lem_18 hw), one_pow]

theorem AbelianHeightsNs528.abelian_heights_prop_of_prime_spectrum_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {r : ℕ} {x : F}
    (h : AbelianHeightsNs528 S r x) : AbelianHeightsNs528 (primeSpectrumPrimeSpectrumDef_6 L S) r (algebraMap F L x) := by
  intro w hw
  obtain ⟨y, hy0, hy⟩ := h _ (abelian_heights_prop_of_prime_spectrum_lem_18 hw)
  refine ⟨Algebra.algebraMap F L y, (map_ne_zero _).mpr hy0, ?_⟩
  rw [← map_pow, ← map_div₀, val_eq_lem_216, hy, one_pow]

end Corollaries
