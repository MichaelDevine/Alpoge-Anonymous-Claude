module
public import Proofs.AbelianHeights.WittSubspaceNs102PrimeSpectrum6

@[expose] public section

namespace WittSubspaceNs102

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

variable (v : HeightOneSpectrum (𝓞 F))

theorem val_iff_lem_328 : valPrimeSpectrumDef_6 v (0 : F) = 0 := by
  simp [valPrimeSpectrumDef_6]

theorem val_iff_lem_332 {x : F} (hx : x ≠ 0) : valPrimeSpectrumDef_6 v x ≠ 0 ↔ v.valuation F x ≠ 1 := by
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold valPrimeSpectrumDef_6
  rw [ne_eq, neg_eq_zero, not_iff_not]
  constructor
  · intro h
    rw [← WithZero.exp_log core_arithmetic_eq_lem_15176, h, WithZero.exp_zero]
  · intro h
    rw [h, WithZero.log_one]

theorem abelian_heights_eq_lem_828 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 v (x * y) = valPrimeSpectrumDef_6 v x + valPrimeSpectrumDef_6 v y := by
  unfold valPrimeSpectrumDef_6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy),
    neg_add]

theorem abelian_heights_eq_zero_of_prime_spectrum_ideal_lem {n m k : ℕ} (hn : (n : 𝓞 F) ∉ v.asIdeal) (hm : m ∣ n ^ k) :
    valPrimeSpectrumDef_6 v (m : F) = 0 := by
  have hm' : (m : 𝓞 F) ∉ v.asIdeal := by
    intro h
    have hdvd : (m : 𝓞 F) ∣ (n : 𝓞 F) ^ k := by
      rw [← Nat.cast_pow]
      exact Nat.cast_dvd_cast hm
    exact hn (v.isPrime.mem_of_pow_mem k (Ideal.mem_of_dvd _ hdvd h))
  unfold valPrimeSpectrumDef_6
  rw [← map_natCast (algebraMap (𝓞 F) F) m, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.2 hm', WithZero.log_one, neg_zero]

theorem abelian_heights_le_of_prime_spectrum_val_lem_2 {n : ℕ} (core_arithmetic_le_lem_1142 : n ≠ 0) (hn : (n : 𝓞 F) ∈ v.asIdeal) :
    1 ≤ valPrimeSpectrumDef_6 v (n : F) := by
  have h_eq_hyp_1548 : (n : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 core_arithmetic_le_lem_1142
  have hlt : v.intValuation (n : 𝓞 F) < 1 := (v.intValuation_lt_one_iff_mem _).2 hn
  have coeff_ne_zero_of_val_lem : v.intValuation (n : 𝓞 F) ≠ 0 := v.intValuation_ne_zero _ h_eq_hyp_1548
  have diff_on_diff_exists_lem_8 : WithZero.log (v.intValuation (n : 𝓞 F)) < 0 :=
    (WithZero.log_lt_iff_lt_exp coeff_ne_zero_of_val_lem).2 (by rwa [WithZero.exp_zero])
  unfold valPrimeSpectrumDef_6
  rw [← map_natCast (algebraMap (𝓞 F) F) n, HeightOneSpectrum.valuation_of_algebraMap]
  omega

theorem witt_subspace_ne_zero_lem_186 {x : F} (hx : valPrimeSpectrumDef_6 v x < 0) : valPrimeSpectrumDef_6 v (x - 1) = valPrimeSpectrumDef_6 v x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [valPrimeSpectrumDef_6] at hx
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hgt : 1 < v.valuation F x := by
    have h0 : (0 : ℤ) < WithZero.log (v.valuation F x) := by
      unfold valPrimeSpectrumDef_6 at hx
      omega
    simpa using (WithZero.lt_log_iff_exp_lt core_arithmetic_eq_lem_15176).1 h0
  unfold valPrimeSpectrumDef_6
  rw [Valuation.map_sub_eq_of_lt_left _ (by rwa [map_one])]

theorem witt_subspace_ne_zero_lem_64 {x : F} (hx : 0 < valPrimeSpectrumDef_6 v x) : valPrimeSpectrumDef_6 v (x - 1) = 0 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [valPrimeSpectrumDef_6] at hx
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have hlt : v.valuation F x < 1 := by
    have h0 : WithZero.log (v.valuation F x) < (0 : ℤ) := by
      unfold valPrimeSpectrumDef_6 at hx
      omega
    simpa using (WithZero.log_lt_iff_lt_exp core_arithmetic_eq_lem_15176).1 h0
  unfold valPrimeSpectrumDef_6
  rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one]), map_one, WithZero.log_one,
    neg_zero]

theorem val_le_lem_252 {x : F} (hx : 0 ≤ valPrimeSpectrumDef_6 v x) : 0 ≤ valPrimeSpectrumDef_6 v (x - 1) := by
  have hle : v.valuation F x ≤ 1 := by
    have h0 : WithZero.log (v.valuation F x) ≤ (0 : ℤ) := by
      unfold valPrimeSpectrumDef_6 at hx
      omega
    simpa using WithZero.le_exp_of_log_le h0
  have hle' : v.valuation F (x - 1) ≤ 1 :=
    Valuation.map_sub_le _ hle (by rw [map_one])
  unfold valPrimeSpectrumDef_6
  rw [Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (v.valuation F (x - 1)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using hle')

theorem fin_place_ideal_norm_ideal_eq_lem_2 {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 v x) := by
  have core_arithmetic_eq_lem_15176 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ core_arithmetic_eq_lem_15176,
    WithZero.toAdd_unzero_eq_log core_arithmetic_eq_lem_15176]
  simp [valPrimeSpectrumDef_6]

end WittSubspaceNs102
