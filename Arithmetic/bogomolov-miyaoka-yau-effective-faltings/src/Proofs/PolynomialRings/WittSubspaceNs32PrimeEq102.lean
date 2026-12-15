module
public import Proofs.WittSubspace.WittSubspaceNs32PrimeEqPred126

public section

namespace Arithmetic2.CurveReduction.WittSubspaceNs32

open Polynomial

private theorem prime_eq_lem_102 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (sumDef_32 p a b) = sumDef_32 p (f a) (f b) := by
  simp only [sumDef_32, map_neg, map_sum, map_mul, map_pow, map_natCast]

private theorem polynomial_rings_eq_lem_3084 (p : ℕ) {R : Type} [CommRing R] (c a b : R) :
    sumDef_32 p (c * a) (c * b) = c ^ p * sumDef_32 p a b := by
  simp only [sumDef_32, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [← Nat.add_sub_cancel' (Finset.mem_Ioo.1 hm).2.le, pow_add, Nat.add_sub_cancel_left]
  ring

private theorem nat_deg_le_lem_116 (p : ℕ) {R : Type} [CommRing R] (b d : R) :
    (sumDef_32 p (X - C b) (C d)).natDegree ≤ p := by
  rw [sumDef_32, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [← C_pow]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_natCast, zero_add]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le b)).trans
    (by have := (Finset.mem_Ioo.1 hm).2; omega))

private theorem mvpoly_poly_prop_of_prime_lem_2 (hmul : IsPrimeEqPred126) {p : ℕ} (hp : p.Prime) :
    let r : MvPolynomial (Fin 3) ℤ := .X 0
    let b : MvPolynomial (Fin 3) ℤ := .X 1
    let s : MvPolynomial (Fin 3) ℤ := .X 2
    sumDef_32 p r b = sumDef_32 p b r ∧
      sumDef_32 p r b + sumDef_32 p s (r + b) = sumDef_32 p s r + sumDef_32 p (s + r) b := by
  intro r b s
  have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h := hmul p hp (MvPolynomial (Fin 3) ℤ)
  refine ⟨mul_left_cancel₀ hp0 ?_, mul_left_cancel₀ hp0 ?_⟩
  · rw [h, h]; ring
  · rw [mul_add, mul_add, h, h, h, h]; ring

theorem polynomial_rings_eq_lem_4978 : IsWittSubspaceEqPred280 := by
  intro hmul p hp R _
  obtain ⟨hsymm, h_step_hyp_48378⟩ := mvpoly_poly_prop_of_prime_lem_2 hmul hp
  refine ⟨fun S _ f a b => prime_eq_lem_102 p f a b, fun a b => ?_, polynomial_rings_eq_lem_3084 p,
    fun r b s => ?_, nat_deg_le_lem_116 p⟩
  · simpa [prime_eq_lem_102] using congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, 0]) hsymm
  · have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r, b, s]) h_step_hyp_48378
    simp only [map_add, prime_eq_lem_102] at h
    simpa using h

end Arithmetic2.CurveReduction.WittSubspaceNs32
