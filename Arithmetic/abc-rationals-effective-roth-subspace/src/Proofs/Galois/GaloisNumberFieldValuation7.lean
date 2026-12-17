import Proofs.WittVector.WittGaloisNumberField3

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs2209
open NumberField IsDedekindDomain

namespace GaloisNumberFieldNs130

variable {L : Type} [Field L] [NumberField L]

theorem aux_lem_136 (w : aux_sym_8528.numberFieldDef_206 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (a * b) =
    aux_sym_8528.aux_sym_5622 w a + aux_sym_8528.aux_sym_5622 w b := by
  unfold aux_sym_8528.aux_sym_5622
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem aux_eq_zero_lem_1744 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hq : aux_sym_8528.auxDef_100 w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    aux_sym_8528.aux_sym_5622 w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have aux_sym_1515 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [aux_sym_8528.aux_sym_5622, aux_sym_1515]

theorem aux_eq_lem_5693 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hq : aux_sym_8528.auxDef_100 w q) {n : ℕ} (hn
    : n ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (n : L) = padicValNat q n * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have aux_sym_5406 : aux_sym_8528.aux_sym_5622 w ((q : L) ^ k) = k * aux_sym_8528.aux_sym_5622 w (q : L) := by
    unfold aux_sym_8528.aux_sym_5622
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, aux_lem_136 w (pow_ne_zero k aux_sym_2439) (Nat.cast_ne_zero.2 hm0), aux_sym_5406,
    aux_eq_zero_lem_1744 hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem aux_eq_lem_10528 {w : aux_sym_8528.numberFieldDef_206 L} {q : ℕ} (hq : aux_sym_8528.auxDef_100 w q) {r : ℚ} (hr
    : r ≠ 0) :
    aux_sym_8528.aux_sym_5622 w (r : L) = padicValRat q r * aux_sym_8528.aux_sym_5622 w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : aux_sym_8528.aux_sym_5622 w (r.num : L) = aux_sym_8528.aux_sym_5622 w (r.num.natAbs : L) := by
    unfold aux_sym_8528.aux_sym_5622
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have aux_sym_2075 : aux_sym_8528.aux_sym_5622 w (r : L) = aux_sym_8528.aux_sym_5622 w (r.num : L) -
      aux_sym_8528.aux_sym_5622 w (r.den : L) := by
    rw [Rat.cast_def]
    unfold aux_sym_8528.aux_sym_5622
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [aux_sym_2075, habs, aux_eq_lem_5693 hq hnum, aux_eq_lem_5693 hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end GaloisNumberFieldNs130

end aux_sym_4781.aux_sym_9190.AuxNs2209
