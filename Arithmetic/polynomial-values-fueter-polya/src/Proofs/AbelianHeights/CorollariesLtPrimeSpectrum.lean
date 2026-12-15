module
public import Proofs.AbelianHeights.CorollariesIdealNormIdeal
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private theorem val_lt_of_prime_spectrum_lem_6 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < valPrimeSpectrumDef_6 v x) : v.valuation F x < 1 := by
  unfold valPrimeSpectrumDef_6 at h
  by_cases hx : v.valuation F x = 0
  · rw [hx]
    exact zero_lt_one
  · have h' : WithZero.log (v.valuation F x) < 0 := by omega
    simpa using (WithZero.log_lt_iff_lt_exp hx).1 h'

private theorem val_lt_of_prime_spectrum_lem_18 {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : 0 < -valPrimeSpectrumDef_6 v x) : 1 < v.valuation F x := by
  unfold valPrimeSpectrumDef_6 at h
  have hx : v.valuation F x ≠ 0 := by
    intro hx
    rw [hx, WithZero.log_zero] at h
    simp at h
  have h' : (0 : ℤ) < WithZero.log (v.valuation F x) := by omega
  simpa using (WithZero.lt_log_iff_exp_lt hx).1 h'

private theorem val_iff_lem_382 (v : HeightOneSpectrum (𝓞 F)) (x : F) : valPrimeSpectrumDef_6 v x⁻¹ = -valPrimeSpectrumDef_6 v x := by
  unfold valPrimeSpectrumDef_6
  rw [map_inv₀, WithZero.log_inv]

private theorem abelian_heights_eq_zero_of_prime_spectrum_ideal_lem {v : HeightOneSpectrum (𝓞 F)} {n : ℕ}
    (h : (n : 𝓞 F) ∉ v.asIdeal) : valPrimeSpectrumDef_6 v (n : F) = 0 := by
  have h1 : v.valuation F (algebraMap (𝓞 F) F (n : 𝓞 F)) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 h
  rw [map_natCast] at h1
  unfold valPrimeSpectrumDef_6
  rw [h1]
  simp

private theorem abelian_heights_eq_of_prime_spectrum_lem_34 {v : HeightOneSpectrum (𝓞 F)} {j : F}
    (h : 0 < -valPrimeSpectrumDef_6 v j) : valPrimeSpectrumDef_6 v (j - 1728) = valPrimeSpectrumDef_6 v j := by
  have hj := val_lt_of_prime_spectrum_lem_18 h
  have h1728 : v.valuation F (1728 : F) ≤ 1 := by
    calc v.valuation F (1728 : F) = v.valuation F (algebraMap (𝓞 F) F 1728) := by
          rw [map_ofNat (algebraMap (𝓞 F) F)]
      _ ≤ 1 := HeightOneSpectrum.valuation_le_one (K := F) v (1728 : 𝓞 F)
  unfold valPrimeSpectrumDef_6
  rw [Valuation.map_sub_eq_of_lt_left _ (h1728.trans_lt hj)]

private theorem prime_spectrum_abs_lt_lem (j : F) :
    {v : HeightOneSpectrum (𝓞 F) |
      0 < -valPrimeSpectrumDef_6 v j ∨ 0 < valPrimeSpectrumDef_6 v j ∨ 0 < valPrimeSpectrumDef_6 v (j - 1728)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) j).union
    ((HeightOneSpectrum.Support.finite (𝓞 F) j⁻¹).union
      (HeightOneSpectrum.Support.finite (𝓞 F) (j - 1728)⁻¹))).subset ?_
  rintro v (h | h | h)
  · exact Or.inl (val_lt_of_prime_spectrum_lem_18 h)
  · refine Or.inr (Or.inl (val_lt_of_prime_spectrum_lem_18 ?_))
    rw [val_iff_lem_382]
    omega
  · refine Or.inr (Or.inr (val_lt_of_prime_spectrum_lem_18 ?_))
    rw [val_iff_lem_382]
    omega

theorem abelian_heights_le_lem_232 (j : F) (p M : ℕ) :
    idealNormIdealDiscrDef (primeSpectrumDef_66 (6 * p) j) + idealNormIdealDiscrDef (primeSpectrumDef_38 (6 * p) M j) ≤
      IsPrimeSpectrumIdealNormIdealEqZeroPred2 M p j := by
  set S : Set (HeightOneSpectrum (𝓞 F)) := {v | valPrimeSpectrumDef_6 v (6 * p : F) = 0 ∧
      ((0 < -valPrimeSpectrumDef_6 v j ∧ -valPrimeSpectrumDef_6 v j < M) ∨ (0 < valPrimeSpectrumDef_6 v j ∧ ¬ (3 : ℤ) ∣ valPrimeSpectrumDef_6 v j) ∨
        (0 < valPrimeSpectrumDef_6 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ valPrimeSpectrumDef_6 v (j - 1728)))} with hS
  have hcast : ((6 * p : ℕ) : F) = 6 * p := by push_cast; ring
  have hfin : S.Finite := (prime_spectrum_abs_lt_lem j).subset (by
    rintro v ⟨-, (h | h | h)⟩
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr h.1))
  have hA : primeSpectrumDef_66 (6 * p) j ⊆ S := by
    rintro v ⟨core_arithmetic_eq_lem_15176, h⟩
    refine ⟨by rw [← hcast]; exact abelian_heights_eq_zero_of_prime_spectrum_ideal_lem core_arithmetic_eq_lem_15176, ?_⟩
    rcases h with h | h | h
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  have hB : primeSpectrumDef_38 (6 * p) M j ⊆ S := by
    rintro v ⟨core_arithmetic_eq_lem_15176, h₁, h₂⟩
    exact ⟨by rw [← hcast]; exact abelian_heights_eq_zero_of_prime_spectrum_ideal_lem core_arithmetic_eq_lem_15176, Or.inl ⟨h₁, h₂⟩⟩
  have hdisj : Disjoint (primeSpectrumDef_66 (6 * p) j) (primeSpectrumDef_38 (6 * p) M j) := by
    rw [Set.disjoint_left]
    rintro v ⟨-, h⟩ ⟨-, h_step_hyp_59630, -⟩
    have hsub := abelian_heights_eq_of_prime_spectrum_lem_34 h_step_hyp_59630
    omega
  have hAB : primeSpectrumDef_66 (6 * p) j ∪ primeSpectrumDef_38 (6 * p) M j ⊆ S := Set.union_subset hA hB
  have key : (∑ᶠ v ∈ primeSpectrumDef_66 (6 * p) j, log (Ideal.absNorm v.asIdeal : ℝ)) +
      ∑ᶠ v ∈ primeSpectrumDef_38 (6 * p) M j, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_mem_union hdisj (hfin.subset hA) (hfin.subset hB), ← Set.union_sdiff_cancel hAB,
      finsum_mem_union Set.disjoint_sdiff_right ((hfin.subset hA).union (hfin.subset hB))
        hfin.sdiff]
    exact le_add_of_nonneg_right
      (finsum_nonneg fun v ↦ finsum_nonneg fun _ ↦ Real.log_natCast_nonneg _)
  unfold idealNormIdealDiscrDef IsPrimeSpectrumIdealNormIdealEqZeroPred2
  rw [← add_div]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end Corollaries
