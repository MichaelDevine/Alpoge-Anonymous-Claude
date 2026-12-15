module
public import Proofs.ArtinGalois.ArtinGaloisNs2960SumProdMem
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct
public import Proofs.WittSubspace.WittSubspaceNs344PadicPrimeAbs

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField IsDedekindDomain

namespace ArtinGaloisNs2968

variable {L : Type} [Field L] [NumberField L]

theorem artin_galois_ne_zero_lem_4 (w : CoreArithmeticInjNs2 L) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) : nat_deg_exists_lem w (a * b) = nat_deg_exists_lem w a + nat_deg_exists_lem w b := by
  unfold nat_deg_exists_lem
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 ha) ((Valuation.ne_zero_iff _).2 hb)]
  ring

theorem sum_prod_mem_lem_162 {ι : Type} (w : CoreArithmeticInjNs2 L) (s : Finset ι) (f : ι → L) (hf : ∀ i ∈ s, f i ≠ 0) :
    nat_deg_exists_lem w (∏ i ∈ s, f i) = ∑ i ∈ s, nat_deg_exists_lem w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nat_deg_exists_lem]
  | insert a s convex_measure_prop_lem_1812 ih =>
    rw [Finset.prod_insert convex_measure_prop_lem_1812, Finset.sum_insert convex_measure_prop_lem_1812,
      artin_galois_ne_zero_lem_4 w (hf a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem witt_subspace_eq_zero_lem_222 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : ¬ q ∣ n) :
    nat_deg_exists_lem w (n : L) = 0 := by
  have hcop : IsCoprime (q : 𝓞 L) (n : 𝓞 L) := by
    have h := (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq.1).2 hn)).map (Int.castRingHom (𝓞 L))
    simpa using h
  have hmem : (n : 𝓞 L) ∉ w.asIdeal := by
    intro h
    obtain ⟨u, v, huv⟩ := hcop
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (huv ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left u hq.2) (w.asIdeal.mul_mem_left v h)))
  have zmodDef_48 : w.valuation L (n : L) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.2 hmem
  simp [nat_deg_exists_lem, zmodDef_48]

theorem padic_val_eq_lem_14 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {n : ℕ} (hn : n ≠ 0) :
    nat_deg_exists_lem w (n : L) = padicValNat q n * nat_deg_exists_lem w (q : L) := by
  have : Fact q.Prime := ⟨hq.1⟩
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn q hq.1.ne_one
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero q)
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have deriv_coeff_nat_deg_le_lem_6 : nat_deg_exists_lem w ((q : L) ^ k) = k * nat_deg_exists_lem w (q : L) := by
    unfold nat_deg_exists_lem
    rw [map_pow, WithZero.log_pow]
    simp
  rw [Nat.cast_mul, Nat.cast_pow, artin_galois_ne_zero_lem_4 w (pow_ne_zero k polynomial_rings_eq_lem_1442) (Nat.cast_ne_zero.2 hm0), deriv_coeff_nat_deg_le_lem_6,
    witt_subspace_eq_zero_lem_222 hq hm, padicValNat.mul (pow_ne_zero k hq.1.ne_zero) hm0,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm]
  simp

theorem padic_val_eq_lem_24 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {r : ℚ} (hr : r ≠ 0) :
    nat_deg_exists_lem w (r : L) = padicValRat q r * nat_deg_exists_lem w (q : L) := by
  have hnum : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)
  have habs : nat_deg_exists_lem w (r.num : L) = nat_deg_exists_lem w (r.num.natAbs : L) := by
    unfold nat_deg_exists_lem
    rcases Int.natAbs_eq r.num with h | h
    · rw [h]; simp
    · rw [h]; simp [Valuation.map_neg]
  have log_height_le_lem_26 : nat_deg_exists_lem w (r : L) = nat_deg_exists_lem w (r.num : L) - nat_deg_exists_lem w (r.den : L) := by
    rw [Rat.cast_def]
    unfold nat_deg_exists_lem
    rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hr)))
      ((Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 r.den_nz))]
    ring
  rw [log_height_le_lem_26, habs, padic_val_eq_lem_14 hq hnum, padic_val_eq_lem_14 hq r.den_nz, padicValRat, padicValInt]
  push_cast
  ring

theorem abelian_heights_ne_zero_lem_384 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) : nat_deg_exists_lem w (q : L) ≠ 0 := by
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.2 hq.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L), HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hq.2
  have diff_on_diff_exists_lem_8 := (WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 polynomial_rings_eq_lem_1442) one_ne_zero).2 hlt
  rw [WithZero.log_one] at diff_on_diff_exists_lem_8
  unfold nat_deg_exists_lem
  omega

variable [IsGalois ℚ L]

theorem padic_val_eq_of_sum_lem_2 {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, matrix_linear_eventually_lem_124 w q (g y) = padicValRat q (Algebra.norm ℚ y) := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have hsum : ∑ g : L ≃ₐ[ℚ] L, nat_deg_exists_lem w (g y) = padicValRat q (Algebra.norm ℚ y) * nat_deg_exists_lem w (q : L) := by
    rw [← sum_prod_mem_lem_162 w _ _ fun g _ => (map_ne_zero g).2 hy, ← Algebra.norm_eq_prod_automorphisms,
      eq_ratCast, padic_val_eq_lem_24 hq hN]
  have coeff_ne_zero_of_val_lem : (nat_deg_exists_lem w (q : L) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (abelian_heights_ne_zero_lem_384 hq)
  rw [finsum_eq_sum_of_fintype]
  unfold matrix_linear_eventually_lem_124
  rw [← Finset.sum_div, ← Int.cast_sum, hsum, Int.cast_mul, mul_div_cancel_right₀ _ coeff_ne_zero_of_val_lem]

theorem log_abs_eq_of_prime_sum_lem (w : Nat.Primes → CoreArithmeticInjNs2 L) (hw : ∀ q : Nat.Primes, Over (w q) q) {y : L} (hy : y ≠ 0) :
    ∑ᶠ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, matrix_linear_eventually_lem_124 (w q) q (g y) * Real.log q =
      Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  have hN : Algebra.norm ℚ y ≠ 0 := Algebra.norm_ne_zero_iff.2 hy
  have h_abs_hyp_36 : ∀ q : Nat.Primes, ∑ᶠ g : L ≃ₐ[ℚ] L, matrix_linear_eventually_lem_124 (w q) q (g y) * Real.log q =
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ) := by
    intro q
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, padic_val_eq_of_sum_lem_2 (hw q) hy]
  have hfin : (Function.support fun q : Nat.Primes =>
      (padicValRat q (Algebra.norm ℚ y) : ℝ) * Real.log (q : ℕ)).Finite :=
    (WittSubspaceNs344.WittSubspaceNs210.padic_val_prime_abs_ne_zero_lem hN).subset fun q hq h => hq (by simp [h])
  have hsum := (WittSubspaceNs344.WittSubspaceNs210.padic_val_has_sum_log_eq_lem_2 hN).tsum_eq
  rw [tsum_eq_finsum hfin] at hsum
  rw [finsum_congr h_abs_hyp_36, hsum]

theorem log_norm_eq_of_sum_lem (τ : L →+* ℂ) {y : L} (hy : y ≠ 0) :
    ∑ᶠ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g y)‖ = -Real.log |((Algebra.norm ℚ y : ℚ) : ℝ)| := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_neg_distrib,
    ← Real.log_prod fun g _ => norm_ne_zero_iff.2 ((map_ne_zero τ).2 ((map_ne_zero g).2 hy)),
    ← norm_prod, ← map_prod, ← Algebra.norm_eq_prod_automorphisms, eq_ratCast, map_ratCast,
    Complex.norm_ratCast]

end ArtinGaloisNs2968

open ArtinGaloisNs2968 in
theorem artin_galois_eq_lem_2242 : GaloisPrimeStruct6 := by
  intro L _ _ _ w τ y hw hy
  unfold logPrimeCardDef
  simp only [id]
  rw [log_abs_eq_of_prime_sum_lem w hw hy, log_norm_eq_of_sum_lem τ hy, add_neg_cancel, zero_div]

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
