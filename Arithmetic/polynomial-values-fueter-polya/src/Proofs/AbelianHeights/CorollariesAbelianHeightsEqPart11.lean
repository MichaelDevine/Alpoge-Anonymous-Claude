module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart3

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma abelian_heights_eq_zero_of_prime_spectrum_lem_4 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    valPrimeSpectrumDef_6 w (0 : L) = 0 := by
  simp [valPrimeSpectrumDef_6]

private lemma abelian_heights_eq_of_prime_spectrum_lem_42 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : valPrimeSpectrumDef_6 w (a * b) = valPrimeSpectrumDef_6 w a + valPrimeSpectrumDef_6 w b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  simp only [valPrimeSpectrumDef_6, map_mul, WithZero.log_mul ha' hb']
  ring

private lemma abelian_heights_eq_of_prime_spectrum_lem_16 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (a : L) (k : ℕ) : valPrimeSpectrumDef_6 w (a ^ k) = k * valPrimeSpectrumDef_6 w a := by
  simp only [valPrimeSpectrumDef_6, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma val_lt_of_prime_spectrum_lem_24 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : valPrimeSpectrumDef_6 w b < valPrimeSpectrumDef_6 w a) : w.valuation L a < w.valuation L b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [← WithZero.log_lt_log ha' hb']
  simp only [valPrimeSpectrumDef_6] at h
  omega

theorem abelian_heights_le_of_poly_prime_spectrum_lem_6 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (P : Polynomial L) (hP : P.Monic) (B : ℝ) (hB : B ≤ 0)
    (hc : ∀ k < P.natDegree, ((P.natDegree - k : ℕ) : ℝ) * B ≤ valPrimeSpectrumDef_6 w (P.coeff k))
    (x : L) (hx : P.eval x = 0) : B ≤ valPrimeSpectrumDef_6 w x := by
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [abelian_heights_eq_zero_of_prime_spectrum_lem_4] at hlt
    push_cast at hlt
    linarith
  have h_nat_deg_ne_zero_hyp : x ^ P.natDegree ≠ 0 := pow_ne_zero _ hx0
  have abs_sum_le_lem_246 : w.valuation L (x ^ P.natDegree) ≠ 0 := (Valuation.ne_zero_iff _).2 h_nat_deg_ne_zero_hyp
  have hsum : P.eval x = ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i + x ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
  have hxd : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  have key : w.valuation L (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) <
      w.valuation L (x ^ P.natDegree) := by
    apply Valuation.map_sum_lt _ abs_sum_le_lem_246
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, zero_mul, map_zero]
      exact zero_lt_iff.2 abs_sum_le_lem_246
    · apply val_lt_of_prime_spectrum_lem_24 w (mul_ne_zero h0 (pow_ne_zero _ hx0)) h_nat_deg_ne_zero_hyp
      rw [abelian_heights_eq_of_prime_spectrum_lem_42 w h0 (pow_ne_zero _ hx0), abelian_heights_eq_of_prime_spectrum_lem_16, abelian_heights_eq_of_prime_spectrum_lem_16]
      have h1 := hc i hi
      rw [Nat.cast_sub hi.le] at h1
      have hi' : (i : ℝ) < P.natDegree := by exact_mod_cast hi
      have hpos : (0 : ℝ) < P.natDegree - i := by linarith
      have h2 : ((P.natDegree : ℝ) - i) * (valPrimeSpectrumDef_6 w x : ℝ) < (P.natDegree - i) * B :=
        mul_lt_mul_of_pos_left hlt hpos
      have h3 : (P.natDegree : ℝ) * (valPrimeSpectrumDef_6 w x : ℝ) <
          (valPrimeSpectrumDef_6 w (P.coeff i) : ℝ) + i * (valPrimeSpectrumDef_6 w x : ℝ) := by
        nlinarith
      exact_mod_cast h3
  rw [hxd, Valuation.map_neg] at key
  exact lt_irrefl _ key

end Corollaries
