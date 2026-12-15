import Proofs.CoreArithmetic.GenusMatrixLinearLe

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.Genus
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def ConvexMeasureNs78 (S : Set R) (y : R⸨X⸩) : Prop := ∀ n, y.coeff n ∈ S

def IsCoeffLePred16 (S : Set R) (k M : ℕ) (y : R⸨X⸩) : Prop := ∀ w : ℕ, w ≤ M → y.coeff ((w : ℤ) - k) ∈ S

def small (g : ℕ) : ℕ := ((4 * g + 2) ^ 4).factorial

def IsCardLePred18 (g : ℕ) (S : Finset ℕ) : Prop := S.card = g ∧ ∀ i ∈ S, 1 ≤ i ∧ i < 2 * g

def CoreArithmeticNs2430.mvpolyPolyMatrixDef_90 (C : CoreArithmeticNs2430 R g) (Φ : R⸨X⸩ → R⸨X⸩) (S : Finset ℕ) : R :=
  (Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.card_le_of_prime_lem_16) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))).det

def IsMvpolyPolySuppEqZeroPred (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := MvPolynomial.aeval ![y, z] F = 0 ∧
  ∀ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def CoreArithmeticNs114 (g : ℕ) (A : Subalgebra R R⸨X⸩) (y : ℕ → R⸨X⸩) : Prop := y (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), y j ∈ A ∧ CoreArithmeticEchelonNs2 j (y j)

def CoeffStruct22 : Prop := ∀ (R : Type) [CommRing R] (μ : Rˣ) (u : R⸨X⸩), u.coeff 1 = μ → (∀ n < 1, u.coeff n = 0) →
  ∃! Φ, IsCoeffEqZeroPred6 μ Φ ∧ Φ (single 1 1) = u

def IdealCoeffStruct : Prop := ∀ (R : Type) [CommRing R], IsCoeffEqZeroPred6 (1 : Rˣ) AlgEquiv.refl ∧ ∀ μ : Rˣ,
  (∃ Φ, IsCoeffEqZeroPred6 μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧ ∀ Φ, IsCoeffEqZeroPred6 μ Φ → IsCoeffEqZeroPred6 μ⁻¹ Φ.symm ∧
    (∀ ν Ψ, IsCoeffEqZeroPred6 ν Ψ → IsCoeffEqZeroPred6 (μ * ν) (Φ.trans Ψ)) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), ∃ Φ', IsCoeffEqZeroPred6 (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) ∧
    ∀ I : Ideal R, ConvexMeasureNs78 I (Φ (single 1 1) - single 1 1) → ∀ y, ConvexMeasureNs78 I (Φ y - y) ∧
      ConvexMeasureNs78 (I ^ 2 : Ideal R) (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y)

def ComplexAnalyticNs2 : Prop := ∀ (R : Type) [CommRing R] (a : ℕ) (y : R⸨X⸩), 0 < a → IsUnit (a : R) → CoreArithmeticEchelonNs2 a y →
  ∃! Φ, IsCoeffEqZeroPred6 1 Φ ∧ Φ y = single (-(a : ℤ)) 1

def MatrixLinearNs1716 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g), C.CoreArithmeticModelNs →
  (∀ y : R⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l) ∧ (∀ j ≥ 2 * g, CoreArithmeticEchelonNs2 j (C.f j)) ∧
  (∀ C' : CoreArithmeticNs2430 R g, C'.CoreArithmeticModelNs → C'.card_le_of_prime_lem_16 = C.card_le_of_prime_lem_16 → C'.ring = C.ring → C' = C) ∧
  C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) ∧
  (∀ μ : Rˣ, ∃ C' Φ, C'.CoreArithmeticModelNs ∧ C.CoreArithmeticNs2712 μ C' ∧ C.MatrixLinearNs62 C' μ Φ ∧ (∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧
    C'.matrix_linear_eq_lem_128 = C.matrix_linear_eq_lem_128 ∧ (C.PolynomialRingsNs74 → C'.PolynomialRingsNs74) ∧ (C.PolynomialRingsNs34 → C'.PolynomialRingsNs34)) ∧
  (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).CoreArithmeticModelNs ∧ (C.map ρ).matrix_linear_eq_lem_128 = ρ C.matrix_linear_eq_lem_128 ∧
    (C.PolynomialRingsNs74 → (C.map ρ).PolynomialRingsNs74) ∧ (∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring) ∧
    ∀ C' μ Φ Φ', C'.CoreArithmeticModelNs → C.MatrixLinearNs62 C' μ Φ → IsCoeffEqZeroPred6 (Units.map (ρ : R →* R') μ) Φ' →
      (∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) → (C.map ρ).MatrixLinearNs62 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ') ∧
  ∀ (R₀ : Type) [CommRing R₀] (ρ : R₀ →+* R), Function.Injective ρ → (∀ j w, C.c j w ∈ ρ.range) →
    ∃ C₀ : CoreArithmeticNs2430 R₀ g, C₀.CoreArithmeticModelNs ∧ C₀.map ρ = C ∧ (C.PolynomialRingsNs74 → C₀.PolynomialRingsNs74) ∧ (C.PolynomialRingsNs34 → C₀.PolynomialRingsNs34)

def CombinatoricsGraphNs704 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : CoreArithmeticNs2430 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ),
  C.CoreArithmeticModelNs → IsCoeffEqZeroPred6 μ Φ → IsCardLePred18 g S → (IsUnit (C.mvpolyPolyMatrixDef_90 Φ S) ↔ ∃ C' : CoreArithmeticNs2430 R g, C'.CoreArithmeticModelNs ∧ C'.card_le_of_prime_lem_16 = S ∧ C.MatrixLinearNs62 C' μ Φ)

def MatrixLinearNs2088 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (A : Subalgebra K K⸨X⸩),
  ((∀ f ∈ A, f.order ≤ 0) → {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g →
    ∃ C : CoreArithmeticNs2430 K g, C.CoreArithmeticModelNs ∧ C.PolynomialRingsNs34 ∧ C.ring = A) ∧
  ∀ C : CoreArithmeticNs2430 K g, C.CoreArithmeticModelNs → C.ring = A → (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g ∧
    ∀ (a : ℕ) (y : A), CoreArithmeticEchelonNs2 a y.1 → 0 < a → Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a

def ArtinGaloisNs24 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → CoreArithmeticEchelonNs2 a y →
  CoreArithmeticEchelonNs2 b z → (∀ F F', IsMvpolyPolySuppEqZeroPred a b y z F → IsMvpolyPolySuppEqZeroPred a b y z F' → F = F') ∧
  (∀ F (S : Subring R), IsMvpolyPolySuppEqZeroPred a b y z F → IsCoeffLePred16 S a (a * b) y → IsCoeffLePred16 S b (a * b) z → ∀ m, F.coeff m ∈ S) ∧
  (∀ F G, IsMvpolyPolySuppEqZeroPred a b y z F → MvPolynomial.aeval ![y, z] G = 0 → F ∣ G) ∧
  ∀ (g : ℕ) (C : CoreArithmeticNs2430 R g), IsDomain R → C.CoreArithmeticModelNs → y ∈ C.ring → z ∈ C.ring → ∃ F, IsMvpolyPolySuppEqZeroPred a b y z F

def Pair : Prop := ∀ (R : Type) [CommRing R] (S : Subring R) (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R),
  0 < a → IsUnit (a : S) → CoreArithmeticEchelonNs2 a y → CoreArithmeticEchelonNs2 b z → IsMvpolyPolySuppEqZeroPred a b y z F → (∀ m, F.coeff m ∈ S) → ConvexMeasureNs78 S y →
    ConvexMeasureNs78 S z

def MvpolyPolyCoprimeStruct : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (a b : ℕ) (y z : E⸨X⸩)
  (F : MvPolynomial (Fin 2) E) (B : ℝ), 0 < a → 0 < b → a.Coprime b → CoreArithmeticEchelonNs2 a y → CoreArithmeticEchelonNs2 b z →
  IsMvpolyPolySuppEqZeroPred a b y z F → 0 < B → (∀ w : ℕ, v (y.coeff ((w : ℤ) - a)) ≤ B ^ w) →
  (∀ w ≤ a * b, v (z.coeff ((w : ℤ) - b)) ≤ B ^ w) → ∀ w : ℕ,
    (1 ≤ v a → v (z.coeff ((w : ℤ) - b)) ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w) ∧
    (IsNonarchimedean v → v (z.coeff ((w : ℤ) - b)) * v a ^ (2 * w) ≤ B ^ w)

def Generate : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R) (g : ℕ) (C : CoreArithmeticNs2430 R g), 0 < g →
  IsUnit (small g : S) → C.CoreArithmeticModelNs →
  (∀ y, CoreArithmeticNs114 g C.ring y → (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), IsCoeffLePred16 S j ((4 * g + 2) ^ 2) (y j)) →
    (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ConvexMeasureNs78 S (y j)) ∧ ∀ h ∈ C.ring, (∀ n < -(2 * g : ℤ), h.coeff n = 0) →
      IsCoeffLePred16 S (2 * g) (2 * g * (2 * g + 1)) h → ConvexMeasureNs78 S h) ∧
  (C.PolynomialRingsNs74 → (∀ p ∈ matrixLinearDef_1230 g, C.c p.1 p.2 ∈ S) → ∀ j w, C.c j w ∈ S)

def PolynomialRingsStruct138 : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (g : ℕ) (C : CoreArithmeticNs2430 E g), 0 < g →
  C.CoreArithmeticModelNs → C.PolynomialRingsNs74 → (∀ p ∈ matrixLinearDef_1268 g, v (C.c p.1 p.2) ≤ 1) → ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ,
    ((∀ a : ℕ, 0 < a → 1 ≤ v a) → v (C.c j w) ≤ (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ w) ∧
    (IsNonarchimedean v → v (C.c j w) * v (small g) ^ (2 * w) ≤ 1)

end Arithmetic2.MilnorWood.Genus
