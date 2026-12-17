module
public import Proofs.Galois.GaloisNumberFieldRingHomEq
public import Proofs.Galois.GaloisNumberFieldMatrix
public import Proofs.Prime.PrimeLogNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs6472
open aux_sym_5167.aux_sym_10678.Core NumberField IsDedekindDomain

namespace GaloisNumberFieldNs124

variable {L : Type} [Field L] [NumberField L]

theorem aux_lem_136 (w : aux_sym_7730 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : aux_sym_61 w (a * b) = aux_sym_61 w a + aux_sym_61 w b := by
  unfold aux_sym_61
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem prod_of_finset_lem_6 {ι : Type} (w : aux_sym_7730 L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    aux_sym_61 w (∏ i ∈ s, f i) = ∑ i ∈ s, aux_sym_61 w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_sym_61]
  | insert a s aux_sym_10975 ih =>
    rw [Finset.prod_insert aux_sym_10975, Finset.sum_insert aux_sym_10975,
      aux_lem_136 w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem aux_eq_zero_lem_1744 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    aux_sym_61 w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have aux_sym_1515 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [aux_sym_61, aux_sym_1515]

theorem aux_eq_lem_5693 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    aux_sym_61 w (n : L) = padicValNat q n * aux_sym_61 w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have aux_sym_5406 : aux_sym_61 w ((q : L) ^ k) = k * aux_sym_61 w (q : L) := by
    unfold aux_sym_61
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, aux_lem_136 w (pow_ne_zero k aux_sym_2439) (Nat.cast_ne_zero.2 hm0), aux_sym_5406,
    aux_eq_zero_lem_1744 hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem aux_eq_lem_10528 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    aux_sym_61 w (r : L) = padicValRat q r * aux_sym_61 w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : aux_sym_61 w (r.num : L) = aux_sym_61 w (r.num.natAbs : L) := by
    unfold aux_sym_61
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have aux_sym_2075 : aux_sym_61 w (r : L) = aux_sym_61 w (r.num : L) - aux_sym_61 w (r.den : L) := by
    rw [Rat.cast_def]
    unfold aux_sym_61
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [aux_sym_2075, habs, aux_eq_lem_5693 hq hnum, aux_eq_lem_5693 hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

theorem aux_ne_zero_lem_1170 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) : aux_sym_61 w (q : L) ≠ 0 := by
  have aux_sym_2439 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have aux_sym_5417 := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 aux_sym_2439) one_ne_zero).2 hlt
  rw [WithZero.log_one] at aux_sym_5417
  unfold aux_sym_61
  omega

variable [IsGalois ℚ L]

theorem alg_hom_norm_eq_lem_6 {w : aux_sym_7730 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, aux_sym_7136 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, aux_sym_61 w (g y) = padicValRat q (Algebra.norm ℚ y) * aux_sym_61 w (q : L) := by
    rw [← prod_of_finset_lem_6 w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, aux_eq_lem_10528 hq hN]
  have aux_sym_8036 : (aux_sym_61 w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (aux_ne_zero_lem_1170 hq)
  rw [finsum_eq_sum_of_fintype]
  unfold aux_sym_7136
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ aux_sym_8036]

theorem aux_lem_5498 (w : Nat.Primes → aux_sym_7730 L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, aux_sym_7136 (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have h_step_12338 : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, aux_sym_7136 (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, alg_hom_norm_eq_lem_6 (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (AuxNs2143.PrimeLogNs.aux_ne_zero_lem_1024 hN).subset fun q hq h => hq (by simp [h])
  have hsum := (AuxNs2143.PrimeLogNs.log_lem_27 hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr h_step_12338, hsum]

theorem alg_hom_norm_eq_of_ring_hom_lem_3 (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]

end GaloisNumberFieldNs124

open GaloisNumberFieldNs124 in
theorem aux_lem_7239 : galoisNumberFieldRingHomDef_8 := by
  intro L _ _ _ w τ y hw hy
  unfold numberFieldRingHomAlgHomDef_2
  simp only [id]
  rw [aux_lem_5498 w hw hy, alg_hom_norm_eq_of_ring_hom_lem_3 τ hy, add_neg_cancel, zero_div]

end aux_sym_5167.aux_sym_10678.AuxNs6472
