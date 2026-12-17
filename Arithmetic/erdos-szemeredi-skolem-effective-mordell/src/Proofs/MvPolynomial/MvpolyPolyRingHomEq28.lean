module
public import Proofs.WittVector.WittNumberFieldPlace9

public section

namespace aux_sym_5167.aux_sym_3096.AuxNs150

open Polynomial

private theorem aux_eq_lem_5860 (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a b : R) : f (aux_decl_454 p a b) = aux_decl_454 p (f a) (f b) := by
  simp only [aux_decl_454, map_neg, map_sum, map_mul, map_pow, map_natCast]

private theorem aux_eq_lem_6901 (p : ℕ) {R : Type} [CommRing R] (c a b : R) :
    aux_decl_454 p (c * a) (c * b) = c ^ p * aux_decl_454 p a b := by
  simp only [aux_decl_454, mul_neg, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun m hm => ?_)
  rw [← Nat.add_sub_cancel' (Finset.mem_Ioo.1 hm).2.le, pow_add, Nat.add_sub_cancel_left]
  ring

private theorem poly_le_lem_79 (p : ℕ) {R : Type} [CommRing R] (b d : R) :
    (aux_decl_454 p (X - C b) (C d)).natDegree ≤ p := by
  rw [aux_decl_454, natDegree_neg]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [← C_pow]
  refine (natDegree_mul_C_le _ _).trans (natDegree_mul_le.trans ?_)
  rw [natDegree_natCast, zero_add]
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_X_sub_C_le b)).trans
    (by have := (Finset.mem_Ioo.1 hm).2; omega))

private theorem mvpoly_of_prime_lem_4 (hmul : primeDef_184) {p : ℕ} (hp : p.Prime) :
    let r : MvPolynomial (Fin 3) ℤ := .X 0
    let b : MvPolynomial (Fin 3) ℤ := .X 1
    let s : MvPolynomial (Fin 3) ℤ := .X 2
    aux_decl_454 p r b = aux_decl_454 p b r ∧
      aux_decl_454 p r b + aux_decl_454 p s (r + b) = aux_decl_454 p s r + aux_decl_454 p (s + r) b := by
  intro r b s
  have hp0 : (p : MvPolynomial (Fin 3) ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h := hmul p hp (MvPolynomial (Fin 3) ℤ)
  refine ⟨mul_left_cancel₀ hp0 ?_, mul_left_cancel₀ hp0 ?_⟩
  · rw [h, h]; ring
  · rw [mul_add, mul_add, h, h, h, h]; ring

theorem aux_lem_22339 : auxDef_2531 := by
  intro hmul p hp R _
  obtain ⟨hsymm, h_step_42802⟩ := mvpoly_of_prime_lem_4 hmul hp
  refine ⟨fun S _ f a b => aux_eq_lem_5860 p f a b, fun a b => ?_, aux_eq_lem_6901 p,
    fun r b s => ?_, poly_le_lem_79 p⟩
  · simpa [aux_eq_lem_5860] using congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![a, b, 0]) hsymm
  · have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![r, b, s]) h_step_42802
    simp only [map_add, aux_eq_lem_5860] at h
    simpa using h

end aux_sym_5167.aux_sym_3096.AuxNs150
