module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPred18
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma ideal_norm_ideal_le_of_prime_spectrum_lem_8 {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ v.asIdeal ∧
      Real.log p ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hN : Ideal.absNorm v.asIdeal ≠ 0 :=
    (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm v)).ne'
  have hmem : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 K) ∈ v.asIdeal := Ideal.absNorm_mem _
  rw [← Nat.prod_primeFactorsList hN, Nat.cast_list_prod, ← Multiset.prod_coe,
    v.isPrime.multiset_prod_mem_iff_exists_mem] at hmem
  obtain ⟨a, ha, hav⟩ := hmem
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp ha)
  refine ⟨q, Nat.prime_of_mem_primeFactorsList hq, hav, ?_⟩
  exact Real.log_le_log (by exact_mod_cast (Nat.prime_of_mem_primeFactorsList hq).pos)
    (by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.dvd_of_mem_primeFactorsList hq))

theorem prime_spectrum_ideal_finrank_exists_lem_2 {K : Type} [Field K] [NumberField K] (x : K) (hx : x ≠ 0) :
    ∃ S : Finset ℕ, (∀ l ∈ S, l.Prime) ∧
      (∀ v : HeightOneSpectrum (𝓞 K), valPrimeSpectrumDef_6 v x ≠ 0 → ∃ l ∈ S, (l : 𝓞 K) ∈ v.asIdeal) ∧
      ∑ l ∈ S, Real.log l ≤ 2 * finrank ℚ K * ht x := by
  classical
  choose p hp h_step_hyp_45388 diff_on_diff_exists_lem_8 using ideal_norm_ideal_le_of_prime_spectrum_lem_8 (K := K)
  refine ⟨(primeSpectrumFinPlaceValDef x).image p, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hl
    exact hp v
  · intro v core_arithmetic_eq_lem_15176
    refine ⟨p v, Finset.mem_image_of_mem _ ((val_iff_of_prime_spectrum_lem_14 hx).mpr fun h1 ↦ core_arithmetic_eq_lem_15176 ?_), h_step_hyp_45388 v⟩
    simp [valPrimeSpectrumDef_6, h1]
  · have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
    calc ∑ l ∈ (primeSpectrumFinPlaceValDef x).image p, Real.log l
        ≤ ∑ v ∈ primeSpectrumFinPlaceValDef x, Real.log (p v) :=
          Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.log_natCast_nonneg _
      _ ≤ ∑ v ∈ primeSpectrumFinPlaceValDef x, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          Finset.sum_le_sum fun v _ ↦ diff_on_diff_exists_lem_8 v
      _ = finrank ℚ K * primeSpectrumIdealNormIdealDef_10 (primeSpectrumFinPlaceValDef x) := by
          rw [primeSpectrumIdealNormIdealDef_10, mul_div_cancel₀ _ hd.ne']
      _ ≤ finrank ℚ K * (2 * ht x) :=
          mul_le_mul_of_nonneg_left (abs_le_lem_1994 x) hd.le
      _ = 2 * finrank ℚ K * ht x := by ring

end Corollaries
