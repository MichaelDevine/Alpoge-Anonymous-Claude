module
public import Proofs.MatrixLinear.MatrixLinearNs24PrimeEqPred8

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

open MvPolynomial

variable {p : ℕ} {R : Type*} [CommRing R] [IsDomain R] [CharZero R]

private theorem polynomial_rings_eq_of_prime_lem_24 (hp : p.Prime) (a b : R) :
    sumDef_32 p a b = sumDef_32 p b a := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := core_arithmetic_eq_of_prime_lem_24 hp a b
  have h₂ := core_arithmetic_eq_of_prime_lem_24 hp b a
  rw [add_comm b a] at h₂
  linear_combination h₂ - h₁

private theorem polynomial_rings_eq_of_prime_lem_50 (hp : p.Prime) (a b c : R) :
    sumDef_32 p a b + sumDef_32 p (a + b) c = sumDef_32 p b c + sumDef_32 p a (b + c) := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := core_arithmetic_eq_of_prime_lem_24 hp a b
  have h₂ := core_arithmetic_eq_of_prime_lem_24 hp (a + b) c
  have h₃ := core_arithmetic_eq_of_prime_lem_24 hp b c
  have h₄ := core_arithmetic_eq_of_prime_lem_24 hp a (b + c)
  rw [add_assoc] at h₂
  linear_combination h₃ + h₄ - h₁ - h₂

private theorem polynomial_rings_eq_of_prime_lem_12 (hp : p.Prime) (a b c : R) :
    sumDef_32 p (c * a) (c * b) = c ^ p * sumDef_32 p a b := by
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero : (p : R) ≠ 0) ?_
  have h₁ := core_arithmetic_eq_of_prime_lem_24 hp (c * a) (c * b)
  have h₂ := core_arithmetic_eq_of_prime_lem_24 hp a b
  rw [← mul_add, mul_pow, mul_pow, mul_pow] at h₁
  linear_combination c ^ p * h₂ - h₁

theorem polynomial_rings_eq_lem_6794 : IsPrimeEqPred8 := by
  intro p hp K _ a b c
  let φ := eval₂Hom (Int.castRingHom K) ![a, b, c]
  have hX : ∀ i, φ (X i) = ![a, b, c] i := fun i => eval₂Hom_X' _ _ _
  have h₁ := congrArg φ (polynomial_rings_eq_of_prime_lem_24 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1))
  have h₂ := congrArg φ (polynomial_rings_eq_of_prime_lem_50 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  have h₃ := congrArg φ (polynomial_rings_eq_of_prime_lem_12 hp (X 0 : MvPolynomial (Fin 3) ℤ) (X 1) (X 2))
  simp only [map_add, map_mul, map_pow, prime_eq_lem_102, hX] at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24
