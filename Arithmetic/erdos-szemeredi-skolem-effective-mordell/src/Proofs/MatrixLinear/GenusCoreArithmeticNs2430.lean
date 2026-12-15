import Mathlib

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus

structure CoreArithmeticNs2430 (R : Type) [CommRing R] (g : ℕ) where
  card_le_of_prime_lem_16 : Finset ℕ
  f : ℕ → R⸨X⸩

namespace CoreArithmeticNs2430
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : CoreArithmeticNs2430 R g)

def c (j : ℕ) (w : ℤ) : R := (C.f j).coeff (w - j)

def ring : Subalgebra R R⸨X⸩ := Algebra.adjoin R (Set.range C.f)

structure CoreArithmeticModelNs : Prop where
  card : C.card_le_of_prime_lem_16.card = g
  range : ∀ i ∈ C.card_le_of_prime_lem_16, 1 ≤ i ∧ i < 2 * g
  one : C.f 0 = 1
  zero : ∀ j ∈ C.card_le_of_prime_lem_16, C.f j = 0
  mvpoly_poly_submodule_exists_lem_28 : ∀ j ∉ C.card_le_of_prime_lem_16, ∀ i ∉ C.card_le_of_prime_lem_16, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0
  mul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)

def map (ρ : R →+* R') : CoreArithmeticNs2430 R' g := ⟨C.card_le_of_prime_lem_16, fun j => (C.f j).map ρ⟩

def CoreArithmeticNs2712 (μ : Rˣ) (C' : CoreArithmeticNs2430 R g) : Prop := C'.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16 ∧ ∀ j w, C'.c j w = (μ ^ w : Rˣ) * C.c j w

def PolynomialRingsNs34 : Prop := ∀ j, ∀ w < 0, C.c j w = 0

def top : ℕ := C.card_le_of_prime_lem_16.sup id

def PolynomialRingsNs74 : Prop := C.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ h < 2 * g, h ∉ C.card_le_of_prime_lem_16 → (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ)) = 0

def derivDef_2 (i : ℕ) (y : R⸨X⸩) : R := y.coeff (-(i : ℤ)) - ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))

def matrix_linear_eq_lem_128 : R := (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_le_of_prime_lem_16} => C.derivDef_2 C.top (HahnSeries.single
  (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1)))).det

end CoreArithmeticNs2430

variable {R : Type} [CommRing R] {g : ℕ}

def CoreArithmeticEchelonNs2 (k : ℕ) (y : R⸨X⸩) : Prop := y.coeff (-(k : ℤ)) = 1 ∧ ∀ n < -(k : ℤ), y.coeff n = 0

def IsCoeffEqZeroPred6 (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop := ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
  (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n

def CoreArithmeticNs2430.MatrixLinearNs62 (C C' : CoreArithmeticNs2430 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  IsCoeffEqZeroPred6 μ Φ ∧ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring

def CoreArithmeticNs2430.ArtinGaloisNs2700 (C : CoreArithmeticNs2430 R g) : Prop := ∃ T : R⸨X⸩, CoreArithmeticEchelonNs2 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ C.ring

def matrixLinearDef_1230 (g : ℕ) : Finset (ℕ × ℤ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(2 * g : ℤ)) ((4 * g + 2) ^ 2)

def matrixLinearDef_1268 (g : ℕ) : Finset (ℕ × ℤ) := Finset.Icc (2 * g) (4 * g + 1) ×ˢ Finset.Icc (1 : ℤ) ((4 * g + 2) ^ 2)

end Arithmetic2.MilnorWood.Genus
