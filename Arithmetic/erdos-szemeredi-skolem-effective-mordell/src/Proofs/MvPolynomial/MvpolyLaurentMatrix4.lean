import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq

noncomputable section

open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def AuxNs381 (S : Set R) (y : R⸨X⸩) : Prop := ∀ n, y.coeff n ∈ S

def laurentCoeffDef_5 (S : Set R) (k M : ℕ) (y : R⸨X⸩) : Prop := ∀ w : ℕ, w ≤ M → y.coeff ((w : ℤ) - k) ∈ S

def small (g : ℕ) : ℕ := ((4 * g + 2) ^ 4).factorial

def auxDef_2399 (g : ℕ) (S : Finset ℕ) : Prop := S.card = g ∧ ∀ i ∈ S, 1 ≤ i ∧ i < 2 * g

def AuxStruct209.laurentMatrixDetDef (C : AuxStruct209 R g) (Φ : R⸨X⸩ → R⸨X⸩) (S : Finset ℕ) : R :=
  (Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.aux_sym_7455) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))).det

def auxDef_10224 (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := MvPolynomial.aeval ![y, z] F = 0 ∧
  ∀ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def AuxNs232 (g : ℕ) (A : Subalgebra R R⸨X⸩) (y : ℕ → R⸨X⸩) : Prop := y (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), y j ∈ A ∧ AuxNs2916 j (y j)

def laurentCoeffDef_3 : Prop := ∀ (R : Type) [CommRing R] (μ : Rˣ) (u : R⸨X⸩), u.coeff 1 = μ → (∀ n < 1, u.coeff n = 0) →
  ∃! Φ, auxDef_8378 μ Φ ∧ Φ (single 1 1) = u

def auxDef_12298 : Prop := ∀ (R : Type) [CommRing R], auxDef_8378 (1 : Rˣ) AlgEquiv.refl ∧ ∀ μ : Rˣ,
  (∃ Φ, auxDef_8378 μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧ ∀ Φ, auxDef_8378 μ Φ → auxDef_8378 μ⁻¹ Φ.symm ∧
    (∀ ν Ψ, auxDef_8378 ν Ψ → auxDef_8378 (μ * ν) (Φ.trans Ψ)) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), ∃ Φ', auxDef_8378 (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) ∧
    ∀ I : Ideal R, AuxNs381 I (Φ (single 1 1) - single 1 1) → ∀ y, AuxNs381 I (Φ y - y) ∧
      AuxNs381 (I ^ 2 : Ideal R) (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y)

def AuxNs153 : Prop := ∀ (R : Type) [CommRing R] (a : ℕ) (y : R⸨X⸩), 0 < a → IsUnit (a : R) → AuxNs2916 a y →
  ∃! Φ, auxDef_8378 1 Φ ∧ Φ y = single (-(a : ℤ)) 1

def AuxNs4260 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g), C.AuxNs91 →
  (∀ y : R⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l) ∧ (∀ j ≥ 2 * g, AuxNs2916 j (C.f j)) ∧
  (∀ C' : AuxStruct209 R g, C'.AuxNs91 → C'.aux_sym_7455 = C.aux_sym_7455 → C'.ring = C.ring → C' = C) ∧
  C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) ∧
  (∀ μ : Rˣ, ∃ C' Φ, C'.AuxNs91 ∧ C.AuxNs4645 μ C' ∧ C.AuxNs199 C' μ Φ ∧ (∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧
    C'.aux_sym_211 = C.aux_sym_211 ∧ (C.AuxNs285 → C'.AuxNs285) ∧ (C.AuxNs124 → C'.AuxNs124)) ∧
  (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).AuxNs91 ∧ (C.map ρ).aux_sym_211 = ρ C.aux_sym_211 ∧
    (C.AuxNs285 → (C.map ρ).AuxNs285) ∧ (∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring) ∧
    ∀ C' μ Φ Φ', C'.AuxNs91 → C.AuxNs199 C' μ Φ → auxDef_8378 (Units.map (ρ : R →* R') μ) Φ' →
      (∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) → (C.map ρ).AuxNs199 (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ') ∧
  ∀ (R₀ : Type) [CommRing R₀] (ρ : R₀ →+* R), Function.Injective ρ → (∀ j w, C.c j w ∈ ρ.range) →
    ∃ C₀ : AuxStruct209 R₀ g, C₀.AuxNs91 ∧ C₀.map ρ = C ∧ (C.AuxNs285 → C₀.AuxNs285) ∧ (C.AuxNs124 → C₀.AuxNs124)

def AuxNs4456 : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : AuxStruct209 R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ),
  C.AuxNs91 → auxDef_8378 μ Φ → auxDef_2399 g S → (IsUnit (C.laurentMatrixDetDef Φ S) ↔ ∃ C' : AuxStruct209 R g, C'.AuxNs91 ∧ C'.aux_sym_7455 = S ∧ C.AuxNs199 C' μ Φ)

def AuxNs5107 : Prop := ∀ (K : Type) [Field K] (g : ℕ) (A : Subalgebra K K⸨X⸩),
  ((∀ f ∈ A, f.order ≤ 0) → {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g →
    ∃ C : AuxStruct209 K g, C.AuxNs91 ∧ C.AuxNs124 ∧ C.ring = A) ∧
  ∀ C : AuxStruct209 K g, C.AuxNs91 → C.ring = A → (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g ∧
    ∀ (a : ℕ) (y : A), AuxNs2916 a y.1 → 0 < a → Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a

def AuxNs185 : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → AuxNs2916 a y →
  AuxNs2916 b z → (∀ F F', auxDef_10224 a b y z F → auxDef_10224 a b y z F' → F = F') ∧
  (∀ F (S : Subring R), auxDef_10224 a b y z F → laurentCoeffDef_5 S a (a * b) y → laurentCoeffDef_5 S b (a * b) z → ∀ m, F.coeff m ∈ S) ∧
  (∀ F G, auxDef_10224 a b y z F → MvPolynomial.aeval ![y, z] G = 0 → F ∣ G) ∧
  ∀ (g : ℕ) (C : AuxStruct209 R g), IsDomain R → C.AuxNs91 → y ∈ C.ring → z ∈ C.ring → ∃ F, auxDef_10224 a b y z F

def Pair : Prop := ∀ (R : Type) [CommRing R] (S : Subring R) (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R),
  0 < a → IsUnit (a : S) → AuxNs2916 a y → AuxNs2916 b z → auxDef_10224 a b y z F → (∀ m, F.coeff m ∈ S) → AuxNs381 S y →
    AuxNs381 S z

def mvpolyLaurentCoprimeDef_2 : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (a b : ℕ) (y z : E⸨X⸩)
  (F : MvPolynomial (Fin 2) E) (B : ℝ), 0 < a → 0 < b → a.Coprime b → AuxNs2916 a y → AuxNs2916 b z →
  auxDef_10224 a b y z F → 0 < B → (∀ w : ℕ, v (y.coeff ((w : ℤ) - a)) ≤ B ^ w) →
  (∀ w ≤ a * b, v (z.coeff ((w : ℤ) - b)) ≤ B ^ w) → ∀ w : ℕ,
    (1 ≤ v a → v (z.coeff ((w : ℤ) - b)) ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w) ∧
    (IsNonarchimedean v → v (z.coeff ((w : ℤ) - b)) * v a ^ (2 * w) ≤ B ^ w)

def auxDef_5462 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R) (g : ℕ) (C : AuxStruct209 R g), 0 < g →
  IsUnit (small g : S) → C.AuxNs91 →
  (∀ y, AuxNs232 g C.ring y → (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurentCoeffDef_5 S j ((4 * g + 2) ^ 2) (y j)) →
    (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs381 S (y j)) ∧ ∀ h ∈ C.ring, (∀ n < -(2 * g : ℤ), h.coeff n = 0) →
      laurentCoeffDef_5 S (2 * g) (2 * g * (2 * g + 1)) h → AuxNs381 S h) ∧
  (C.AuxNs285 → (∀ p ∈ aux_sym_8337 g, C.c p.1 p.2 ∈ S) → ∀ j w, C.c j w ∈ S)

def auxDef_4224 : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (g : ℕ) (C : AuxStruct209 E g), 0 < g →
  C.AuxNs91 → C.AuxNs285 → (∀ p ∈ finsetDef_352 g, v (C.c p.1 p.2) ≤ 1) → ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ,
    ((∀ a : ℕ, 0 < a → 1 ≤ v a) → v (C.c j w) ≤ (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ w) ∧
    (IsNonarchimedean v → v (C.c j w) * v (small g) ^ (2 * w) ≤ 1)

end aux_sym_5167.aux_sym_7962.AuxNs3968
