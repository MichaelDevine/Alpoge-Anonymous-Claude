module
public import Proofs.Weierstrass.WeierstrassGaloisNumberField25

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma aux_eq_zero_lem_701 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    aux_sym_7900 w (0 : L) = 0 := by
  simp [aux_sym_7900]

private lemma aux_eq_lem_12797 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_7900 w (a * b) = aux_sym_7900 w a + aux_sym_7900 w b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  simp only [aux_sym_7900, map_mul, WithZero.log_mul ha' hb']
  ring

private lemma aux_eq_lem_3675 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (a : L) (k : ℕ) : aux_sym_7900 w (a ^ k) = k * aux_sym_7900 w a := by
  simp only [aux_sym_7900, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma lt_of_number_field_lem_6 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : aux_sym_7900 w b < aux_sym_7900 w a) : w.valuation L a < w.valuation L b := by
  have ha' : w.valuation L a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  have hb' : w.valuation L b ≠ 0 := (Valuation.ne_zero_iff _).2 hb
  rw [← WithZero.log_lt_log ha' hb']
  simp only [aux_sym_7900] at h
  omega

theorem le_of_number_field_poly_lem_13 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (P : Polynomial L) (hP : P.Monic) (B : ℝ) (hB : B ≤ 0)
    (hc : ∀ k < P.natDegree, ((P.natDegree - k : ℕ) : ℝ) * B ≤ aux_sym_7900 w (P.coeff k))
    (x : L) (hx : P.eval x = 0) : B ≤ aux_sym_7900 w x := by
  by_contra hlt
  push Not at hlt
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [aux_eq_zero_lem_701] at hlt
    push_cast at hlt
    linarith
  have h_step_14272 : x ^ P.natDegree ≠ 0 := pow_ne_zero _ hx0
  have aux_sym_10642 : w.valuation L (x ^ P.natDegree) ≠ 0 := (Valuation.ne_zero_iff _).2 h_step_14272
  have hsum : P.eval x = ∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i + x ^ P.natDegree := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, one_mul]
  have hxd : x ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i := by
    rw [hsum] at hx
    linear_combination hx
  have key : w.valuation L (∑ i ∈ Finset.range P.natDegree, P.coeff i * x ^ i) <
      w.valuation L (x ^ P.natDegree) := by
    apply Valuation.map_sum_lt _ aux_sym_10642
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, zero_mul, map_zero]
      exact zero_lt_iff.2 aux_sym_10642
    · apply lt_of_number_field_lem_6 w (mul_ne_zero h0 (pow_ne_zero _ hx0)) h_step_14272
      rw [aux_eq_lem_12797 w h0 (pow_ne_zero _ hx0), aux_eq_lem_3675, aux_eq_lem_3675]
      have h1 := hc i hi
      rw [Nat.cast_sub hi.le] at h1
      have hi' : (i : ℝ) < P.natDegree := by exact_mod_cast hi
      have hpos : (0 : ℝ) < P.natDegree - i := by linarith
      have h2 : ((P.natDegree : ℝ) - i) * (aux_sym_7900 w x : ℝ) < (P.natDegree - i) * B :=
        mul_lt_mul_of_pos_left hlt hpos
      have h3 : (P.natDegree : ℝ) * (aux_sym_7900 w x : ℝ) <
          (aux_sym_7900 w (P.coeff i) : ℝ) + i * (aux_sym_7900 w x : ℝ) := by
        nlinarith
      exact_mod_cast h3
  rw [hxd, Valuation.map_neg] at key
  exact lt_irrefl _ key

end AuxNs3019
