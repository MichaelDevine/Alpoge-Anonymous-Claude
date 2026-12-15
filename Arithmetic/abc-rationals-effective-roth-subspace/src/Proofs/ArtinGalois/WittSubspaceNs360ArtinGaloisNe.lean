import Proofs.WittSubspace.WittSubspaceNs940PrimeSpectrum62

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360
open NumberField IsDedekindDomain

namespace ArtinGaloisNs3110

variable {L : Type} [Field L] [NumberField L]

theorem artin_galois_ne_zero_lem_4 (w : WittSubspaceNs940.primeSpectrumDef_62 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (a * b) =
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w a + WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w b := by
  unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem witt_subspace_eq_zero_lem_222 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hq : WittSubspaceNs940.LiesOver2 w q)
    {n : ℕ} (hn : ¬ q ∣ n) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map
        (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have zmodDef_48 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6, zmodDef_48]

theorem padic_val_eq_lem_14 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hq : WittSubspaceNs940.LiesOver2 w q) {n : ℕ} (hn
    : n ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (n : L) = padicValNat q n * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have deriv_coeff_nat_deg_le_lem_6 : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w ((q : L) ^ k) = k * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
    unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, artin_galois_ne_zero_lem_4 w (pow_ne_zero k polynomial_rings_eq_lem_1442) (Nat.cast_ne_zero.2 hm0), deriv_coeff_nat_deg_le_lem_6,
    witt_subspace_eq_zero_lem_222 hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem padic_val_eq_lem_24 {w : WittSubspaceNs940.primeSpectrumDef_62 L} {q : ℕ} (hq : WittSubspaceNs940.LiesOver2 w q) {r : ℚ} (hr
    : r ≠ 0) :
    WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (r : L) = padicValRat q r * WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (r.num : L) = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (r.num.natAbs : L) := by
    unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have log_height_le_lem_26 : WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (r : L) = WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (r.num : L) -
      WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6 w (r.den : L) := by
    rw [Rat.cast_def]
    unfold WittSubspaceNs940.IsSubmoduleAbsSubmoduleExistsPred6
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2
      (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [log_height_le_lem_26, habs, padic_val_eq_lem_14 hq hnum, padic_val_eq_lem_14 hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

variable [IsGalois ℚ L]

end ArtinGaloisNs3110

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs360
