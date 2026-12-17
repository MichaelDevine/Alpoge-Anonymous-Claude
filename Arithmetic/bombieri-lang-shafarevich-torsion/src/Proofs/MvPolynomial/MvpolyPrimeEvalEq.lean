module
public import Proofs.WittVector.WittDerivationKaehler

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem eq_of_prime_lem_56 (hp : p.Prime) (a b : R) :
    aux_decl_454 p a b = aux_decl_454 p b a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := eq_of_prime_lem_19 hp a b
  have h₂ := eq_of_prime_lem_19 hp b a
  rw [add_comm b a] at h₂
  linear_combination h₂ - h₁

private theorem eq_of_prime_lem_118 (hp : p.Prime) (a b c : R) :
    aux_decl_454 p a b + aux_decl_454 p (a + b) c = aux_decl_454 p b c + aux_decl_454 p a (b + c) := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := eq_of_prime_lem_19 hp a b
  have h₂ := eq_of_prime_lem_19 hp (a + b) c
  have h₃ := eq_of_prime_lem_19 hp b c
  have h₄ := eq_of_prime_lem_19 hp a (b + c)
  rw [add_assoc] at h₂
  linear_combination h₃ + h₄ - h₁ - h₂

private theorem eq_of_prime_lem_27 (hp : p.Prime) (a b c : R) :
    aux_decl_454 p (c * a) (c * b) = c ^ p * aux_decl_454 p a b := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := eq_of_prime_lem_19 hp (c * a) (c * b)
  have h₂ := eq_of_prime_lem_19 hp a b
  rw [← mul_add, mul_pow, mul_pow, mul_pow] at h₁
  linear_combination c ^ p * h₂ - h₁

theorem aux_lem_30552 : auxDef_1842 := by
  intro p hp K _ a b c
  let φ := eval₂Hom (Int.castRingHom K) ![a, b, c]
  have hX : ∀ i, φ (X i) = ![a, b, c] i := fun i => eval₂Hom_X' _ _ _
  have h₁ := congrArg φ (eq_of_prime_lem_56 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1))
  have h₂ := congrArg φ (eq_of_prime_lem_118 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  have h₃ := congrArg φ (eq_of_prime_lem_27 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  simp only [map_add, map_mul, map_pow, aux_eq_lem_5860, hX] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
