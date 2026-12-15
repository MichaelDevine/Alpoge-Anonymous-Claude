import Proofs.AbelianHeights.AllDegreesFormDiscrFinrankLog

namespace Arithmetic2.AllDegreesForm
open NumberField MvPolynomial IsDedekindDomain

theorem log_le_lem_490 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x := by
  unfold AbcStatement.logarithmicRadical
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma val_eq_of_prime_spectrum_lem_82 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) :
    v.valuation F ((a : F) / b) = v.intValuation a / v.intValuation b ∧
      v.valuation F ((a : F) / b - 1) = v.intValuation (a - b) / v.intValuation b := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  have hsub : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    field_simp
  rw [hsub, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, and_self]

private lemma prime_spectrum_abs_lt_lem_2 {F : Type} [Field F] [NumberField F] (r : 𝓞 F) (hr : r ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.intValuation r < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])

theorem abelian_heights_le_lem_672 {F : Type} [Field F] [NumberField F] (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    IsMvpolyPolyPrimeSpectrumLtPred 3 (X 0 * X 1 * (X 0 - X 1)) a b ≤ AbcStatement.logarithmicRadical ((a : F) / b) := by
  unfold IsMvpolyPolyPrimeSpectrumLtPred AbcStatement.logarithmicRadical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) =
      a * b * (a - b) := by simp
  simp only [heval]
  have hr : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have h_le_hyp_10214 : {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3} ⊆
      {v | v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} := by
    intro v core_arithmetic_eq_lem_15176
    simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := val_eq_of_prime_spectrum_lem_82 v a b hb
    have hbv : v.intValuation b ≠ 0 := v.intValuation_ne_zero b hb
    rw [e1, div_eq_one_iff_eq hbv] at h1
    rw [e2, div_eq_one_iff_eq hbv] at h2
    rw [map_mul, map_mul, h1, h2, max_self, pow_three, mul_assoc] at core_arithmetic_eq_lem_15176
    exact lt_irrefl _ core_arithmetic_eq_lem_15176
  have hRS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} ⊆
      {v | v.intValuation (a * b * (a - b)) < 1} := by
    intro v core_arithmetic_eq_lem_15176
    simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
    by_contra h
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem] at h
    have h3 : a - b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    obtain ⟨e1, e2⟩ := val_eq_of_prime_spectrum_lem_82 v a b hb
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
    rw [e1, e2, h1, h2, h3, div_one] at core_arithmetic_eq_lem_15176
    simp at core_arithmetic_eq_lem_15176
  have hS := prime_spectrum_abs_lt_lem_2 (a * b * (a - b)) hr
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3},
      Real.log (Ideal.absNorm v.asIdeal) ≤
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1},
      Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (h_le_hyp_10214.trans hRS)),
    finsum_mem_eq_finite_toFinset_sum _ (hS.subset hRS)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using h_le_hyp_10214)
    fun _ _ _ => Real.log_natCast_nonneg _

end Arithmetic2.AllDegreesForm
