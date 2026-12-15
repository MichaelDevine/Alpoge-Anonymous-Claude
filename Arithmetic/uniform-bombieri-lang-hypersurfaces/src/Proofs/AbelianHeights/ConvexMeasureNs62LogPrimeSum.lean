module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem log_prime_sum_ne_zero_lem (n : ℕ) : log (naturalRadical n) = ∑ l ∈ n.primeFactors, log l := by
  rw [naturalRadical, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hl).ne_zero]

theorem sum_le_of_prime_lem_42 {m : ℕ} (hm : m ≠ 0) (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ l ∣ m) :
    ∑ l ∈ P, log l ≤ log m := by
  have hdvd : ∏ l ∈ P, l ∣ m :=
    Finset.prod_primes_dvd m (fun l hl => (hP l hl).1.prime) fun l hl => (hP l hl).2
  rw [← Real.log_prod fun l hl => Nat.cast_ne_zero.2 (hP l hl).1.ne_zero, ← Nat.cast_prod]
  refine Real.log_le_log ?_ ?_
  · exact_mod_cast Finset.prod_pos fun l hl => (hP l hl).1.pos
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd

variable {F : Type} [Field F] [NumberField F]

private lemma prime_spectrum_fin_place_ideal_norm_ne_zero_lem (v : HeightOneSpectrum (𝓞 F)) :
    0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le)

theorem ideal_norm_ideal_finrank_le_lem_20 (x : F) : 0 ≤ IsPrimeSpectrumIdealNormIdealLtPred2 x := by
  unfold IsPrimeSpectrumIdealNormIdealLtPred2
  exact div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => prime_spectrum_fin_place_ideal_norm_ne_zero_lem v)
    (Nat.cast_nonneg _)

private lemma ideal_norm_ideal_finrank_eq_lem (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 F)}) = n ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 F)) n, Algebra.norm_algebraMap,
    RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private lemma ideal_norm_ideal_exists_of_prime_spectrum_lem {v : HeightOneSpectrum (𝓞 F)} {l : ℕ} (hl : l.Prime)
    (hlv : (l : 𝓞 F) ∈ v.asIdeal) : ∃ k, 0 < k ∧ Ideal.absNorm v.asIdeal = l ^ k := by
  have hdvd : Ideal.absNorm v.asIdeal ∣ l ^ finrank ℚ F := by
    rw [← ideal_norm_ideal_finrank_eq_lem]
    exact map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr hlv)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hl).mp hdvd
  refine ⟨k, Nat.pos_of_ne_zero fun core_arithmetic_exists_lem_758 => ?_, hk⟩
  have h1 := NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, core_arithmetic_exists_lem_758, pow_zero] at h1
  exact lt_irrefl _ h1

theorem finrank_sum_le_of_prime_spectrum_ideal_lem (x : F) (P : Finset ℕ)
    (hP : ∀ l ∈ P, l.Prime ∧ ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F x) :
    ∑ l ∈ P, log l ≤ finrank ℚ F * IsPrimeSpectrumIdealNormIdealLtPred2 x := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨l₀, hl₀⟩
  · simpa using mul_nonneg (Nat.cast_nonneg (finrank ℚ F)) (ideal_norm_ideal_finrank_le_lem_20 x)
  have : Nonempty (HeightOneSpectrum (𝓞 F)) := ⟨(hP l₀ hl₀).2.choose⟩
  choose! V h_step_hyp_35314 h_step_hyp_45048 using fun l hl => (hP l hl).2
  have hfin := HeightOneSpectrum.Support.finite (R := 𝓞 F) x
  have hd : (finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have h_integral_hyp_2 : (finrank ℚ F : ℝ) * IsPrimeSpectrumIdealNormIdealLtPred2 x =
      ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [IsPrimeSpectrumIdealNormIdealLtPred2, mul_div_cancel₀ _ hd]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  rw [h_integral_hyp_2]
  have hinj : Set.InjOn V P := by
    intro l hl l' hl' h
    obtain ⟨k, hk, hkv⟩ := ideal_norm_ideal_exists_of_prime_spectrum_lem (hP l hl).1 (h_step_hyp_35314 l hl)
    obtain ⟨k', -, h_step_hyp_20728⟩ := ideal_norm_ideal_exists_of_prime_spectrum_lem (hP l' hl').1 (h_step_hyp_35314 l' hl')
    rw [h, h_step_hyp_20728] at hkv
    have hdvd : l ∣ l' ^ k' := hkv ▸ dvd_pow_self l hk.ne'
    exact (Nat.prime_dvd_prime_iff_eq (hP l hl).1 (hP l' hl').1).mp
      ((hP l hl).1.dvd_of_dvd_pow hdvd)
  calc ∑ l ∈ P, log (l : ℝ) ≤ ∑ l ∈ P, log (Ideal.absNorm (V l).asIdeal : ℝ) := by
        refine Finset.sum_le_sum fun l hl => ?_
        obtain ⟨k, hk, hkv⟩ := ideal_norm_ideal_exists_of_prime_spectrum_lem (hP l hl).1 (h_step_hyp_35314 l hl)
        refine Real.log_le_log (by exact_mod_cast (hP l hl).1.pos) ?_
        rw [hkv]
        exact_mod_cast Nat.le_self_pow hk.ne' l
    _ = ∑ v ∈ P.image V, log (Ideal.absNorm v.asIdeal : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ v ∈ hfin.toFinset, log (Ideal.absNorm v.asIdeal : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun v core_arithmetic_eq_lem_15176 => ?_) fun v _ _ =>
          prime_spectrum_fin_place_ideal_norm_ne_zero_lem v
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
        exact hfin.mem_toFinset.2 (h_step_hyp_45048 l hl)

private lemma val_iff_lem_412 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    (y : L) : 0 ≤ valPrimeSpectrumDef_6 w y ↔ w.valuation L y ≤ 1 := by
  unfold valPrimeSpectrumDef_6
  by_cases hy : w.valuation L y = 0
  · simp [hy]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hy, WithZero.exp_zero]

theorem abelian_heights_le_of_prime_spectrum_ideal_lem_2 {L : Type} [Field L] [NumberField L] (a : F →+* L) {x : F}
    {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hw : w.valuation L (l : L) < 1)
    (h : ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F x ≤ 1) :
    0 ≤ valPrimeSpectrumDef_6 w (a x) := by
  let _ : Algebra F L := a.toAlgebra
  let v : HeightOneSpectrum (𝓞 F) :=
    { asIdeal := Ideal.under (𝓞 F) w.asIdeal
      isPrime := inferInstance
      ne_bot := Ideal.under_ne_bot (𝓞 F) w.ne_bot }
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have h_log_height_eq_hyp_10 : (l : 𝓞 L) ∈ w.asIdeal := by
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L)]
    exact_mod_cast hw
  have hlv : (l : 𝓞 F) ∈ v.asIdeal := by
    show (l : 𝓞 F) ∈ Ideal.comap (algebraMap (𝓞 F) (𝓞 L)) w.asIdeal
    rw [Ideal.mem_comap, map_natCast]
    exact h_log_height_eq_hyp_10
  rw [val_iff_lem_412, show a x = algebraMap F L x from rfl,
    ← HeightOneSpectrum.valuation_liesOver L v w x]
  exact pow_le_one' (h v hlv) _

end Corollaries.ConvexMeasureNs62
