module
public import Proofs.PolynomialRings.MatrixLinearNs2836MvpolyPolyPred44

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial MatrixLinearNs24

variable {p : ℕ}

private theorem polynomial_rings_eq_of_prime_lem_54 (hp : p.Prime) {S : Type*} [CommRing S] (h : (p : S) = 0)
    (a b : S) : (a + b) ^ p = a ^ p + b ^ p := by
  rw [core_arithmetic_eq_of_prime_lem_24 hp, h, zero_mul, add_zero]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {H S κ : Type*} [CommRing H] [CommRing S] (x : H →+* S) (z : κ → H)
    (P : MvPolynomial κ ℤ) : x (aeval z P) = aeval (x ∘ z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

private theorem polynomial_rings_eq_of_prime_lem_36 [hp : Fact p.Prime] (n : ℤ) :
    (n + 1 - (n + 1) ^ p) / p = (n - n ^ p) / p - sumDef_32 p n 1 := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hd : ∀ n : ℤ, (p : ℤ) * ((n - n ^ p) / p) = n - n ^ p := fun n =>
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp))
  refine mul_left_cancel₀ hp0 ?_
  rw [mul_sub, hd, hd, core_arithmetic_eq_of_prime_lem_24 hp.out]
  ring

private theorem polynomial_rings_eq_of_prime_lem_64 [hp : Fact p.Prime] {H S : Type*} [CommRing H] [CommRing S]
    {x : H →+* S} {δ : H → S} (h : CoreArithmeticNs1076 p x 1 δ) (n : ℤ) :
    δ n = (((n - n ^ p) / p : ℤ) : S) := by
  have key : ∀ n : ℤ, δ ((n + 1 : ℤ) : H) = δ (n : H) - ((sumDef_32 p n 1 : ℤ) : S) := by
    intro n
    rw [Int.cast_add, Int.cast_one, h.map_add, h.matrix_eq_lem, map_intCast, map_one, one_mul, add_zero]
    congr 1
    simpa using (prime_eq_lem_102 (p := p) (Int.castRingHom S) n 1).symm
  have back : ∀ n : ℤ, δ ((n + 1 : ℤ) : H) = (((n + 1 - (n + 1) ^ p) / p : ℤ) : S) →
      δ (n : H) = (((n - n ^ p) / p : ℤ) : S) := by
    intro n hn
    rw [key, polynomial_rings_eq_of_prime_lem_36, Int.cast_sub] at hn
    exact sub_left_injective hn
  refine Int.induction_on n ?_ ?_ ?_
  · simp [h.core_arithmetic_eq_zero_lem_6, zero_pow hp.out.ne_zero]
  · intro i hi
    rw [key, hi, polynomial_rings_eq_of_prime_lem_36, Int.cast_sub]
  · intro i hi
    apply back
    rwa [sub_add_cancel]

public theorem mvpoly_poly_deriv_eq_zero_lem_40 : IsMvpolyPolyDerivExistsPred4 := by
  intro p hp κ _ P
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C ((a - a ^ p) / p), fun H S _ _ x δ z hpS h => ?_⟩
    have h0 : ∀ l, pderiv l (C a : MvPolynomial κ ℤ) = 0 := fun l => pderiv_C
    simp only [h0, map_zero, zero_pow hp.out.ne_zero, zero_mul, Finset.sum_const_zero, add_zero]
    rw [aeval_C, aeval_C, algebraMap_int_eq, algebraMap_int_eq, eq_intCast, eq_intCast]
    exact polynomial_rings_eq_of_prime_lem_64 h a
  | add P P' hP hP' =>
    obtain ⟨Q, hQ⟩ := hP
    obtain ⟨Q', hQ'⟩ := hP'
    refine ⟨Q + Q' - sumDef_32 p P P', fun H S _ _ x δ z hpS h => ?_⟩
    have hc : aeval (x ∘ z) (sumDef_32 p P P') = sumDef_32 p (aeval (x ∘ z) P) (aeval (x ∘ z) P') := by
      simpa using prime_eq_lem_102 (p := p) (aeval (R := ℤ) (x ∘ z)).toRingHom P P'
    have hs : ∀ l, aeval (x ∘ z) (pderiv l (P + P')) ^ p =
        aeval (x ∘ z) (pderiv l P) ^ p + aeval (x ∘ z) (pderiv l P') ^ p := fun l => by
      rw [map_add, map_add, polynomial_rings_eq_of_prime_lem_54 hp.out hpS]
    rw [map_add (aeval z) P P', h.map_add, hQ H S x δ z hpS h, hQ' H S x δ z hpS h,
      polynomial_rings_eq_of_mvpoly_poly_lem_142 x z P, polynomial_rings_eq_of_mvpoly_poly_lem_142 x z P', map_sub, map_add, hc]
    simp only [hs, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X P i hP =>
    obtain ⟨Q, hQ⟩ := hP
    refine ⟨X i ^ p * Q, fun H S _ _ x δ z hpS h => ?_⟩
    have hs : ∀ l, aeval (x ∘ z) (pderiv l (P * X i)) ^ p * δ (z l) =
        x (z i) ^ p * (aeval (x ∘ z) (pderiv l P) ^ p * δ (z l)) +
        aeval (x ∘ z) P ^ p * (aeval (x ∘ z) (pderiv l (X i)) ^ p * δ (z l)) := fun l => by
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, Function.comp_apply]
      rw [polynomial_rings_eq_of_prime_lem_54 hp.out hpS, mul_pow, mul_pow]
      ring
    have hi : ∑ l, aeval (x ∘ z) (pderiv l (X i : MvPolynomial κ ℤ)) ^ p * δ (z l) = δ (z i) := by
      rw [Finset.sum_eq_single i (fun l _ hl => by
          rw [pderiv_X_of_ne hl.symm, map_zero, zero_pow hp.out.ne_zero, zero_mul])
        (fun hi => absurd (Finset.mem_univ i) hi), pderiv_X_self, map_one, one_pow, one_mul]
    rw [map_mul (aeval z), aeval_X, h.map_mul, hQ H S x δ z hpS h, polynomial_rings_eq_of_mvpoly_poly_lem_142,
      Finset.sum_congr rfl fun l _ => hs l, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hi, map_mul, map_pow, aeval_X, Function.comp_apply]
    ring

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
