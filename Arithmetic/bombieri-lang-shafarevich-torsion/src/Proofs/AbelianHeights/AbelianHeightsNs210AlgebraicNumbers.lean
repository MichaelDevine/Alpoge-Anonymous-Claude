import Mathlib

namespace AbelianHeightsNs210

open NumberField Height MvPolynomial IsDedekindDomain IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ

section
variable (F : Type) [Field F] [Algebra AlgebraicNumbers F]

def CoreArithmeticNs226 := {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : AlgebraicNumbers, a ≠ 0 → v (algebraMap AlgebraicNumbers F a) = 1}

def Genus (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : CoreArithmeticNs226 F →₀ ℤ, N ≤ D.degree →
  (finrank AlgebraicNumbers (Submodule.span AlgebraicNumbers {f : F | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def HasLargeHeight (G : MvPolynomial (Fin 2) AlgebraicNumbers) : Prop :=
  Irreducible G ∧ (∀ u v : RatFunc AlgebraicNumbers, aeval ![u, v] G = 0 → ∃ a b, u = RatFunc.C a ∧ v = RatFunc.C b) ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers F) (x y : F) (g : ℕ),
      Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ Genus F g

noncomputable def tensor_liouville_eq_lem_910 {R : Type} [CommRing R] (l : List (List R)) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range (l.getD j []).length,
    C ((l.getD j []).getD i 0) * X 0 ^ i * X 1 ^ j

def ArtinGaloisNs1958 (n c : ℕ) : Prop := ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
  (a + b) ^ n ≤ c * (∏ p ∈ (a * b * (a + b)).primeFactors, p) ^ (n + 1)

noncomputable def sum_mem_of_ideal_lem_10 {K : Type} [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)

def MatrixLinearNs622 (K : Type) [Field K] [NumberField K] (n c : ℕ) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ (1 + 1 / n) * sum_mem_of_ideal_lem_10 x + c

def ConvexMeasurePermNs (n : ℕ) (K : Type) [Field K] [NumberField K] : Prop := finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n

def CoreArithmeticNs3170 [Primcodable AlgebraicNumbers] : Prop := (Computable₂ fun a b : AlgebraicNumbers => a + b) ∧ Computable₂ fun a b : AlgebraicNumbers => a * b

def IsComputableExistsPred60 : Prop :=
  ∃ (E : List (List ℤ) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ g, HasLargeHeight (map (Int.castRingHom AlgebraicNumbers) (tensor_liouville_eq_lem_910 g)) → ∃ n ∈ E g, 0 < n ∧ ∀ c, ArtinGaloisNs1958 n c →
      ∀ x y : ℚ, aeval ![x, y] (tensor_liouville_eq_lem_910 g) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def ConvexMeasureNs846 : Prop :=
  ∀ [Primcodable AlgebraicNumbers], CoreArithmeticNs3170 → ∃ (E : List (List AlgebraicNumbers) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ l, HasLargeHeight (tensor_liouville_eq_lem_910 l) → ∃ e ∈ E l, ∀ (n c : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers),
      e ≤ n → ConvexMeasurePermNs n K → MatrixLinearNs622 K (2 * n + 1) c →
        ∀ x y : K, eval ![i x, i y] (tensor_liouville_eq_lem_910 l) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def IsComputableExistsPred166 : Prop := ∃ C : ℕ → ℕ, Computable C ∧ ∀ n, 0 < n → ArtinGaloisNs1958 n (C n)

def ExplicitBounds : Prop := ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K], ConvexMeasurePermNs n K → MatrixLinearNs622 K n (C n)

def IsAbelianHeightsIffPred6 : Prop :=
  ∃ A : List (List ℤ) →. List (ℤ × ℤ × ℤ), Partrec A ∧ ∀ g, HasLargeHeight (map (Int.castRingHom AlgebraicNumbers) (tensor_liouville_eq_lem_910 g)) →
    ∃ out ∈ A g, ∀ x y : ℚ, aeval ![x, y] (tensor_liouville_eq_lem_910 g) = 0 ↔
      ∃ P ∈ out, P.2.2 ≠ 0 ∧ x = P.1 / P.2.2 ∧ y = P.2.1 / P.2.2

def IsMatrixIffPred : Prop :=
  ∀ [Primcodable AlgebraicNumbers], CoreArithmeticNs3170 → ∃ A : AlgebraicNumbers × List (List AlgebraicNumbers) →. List (AlgebraicNumbers × AlgebraicNumbers), Partrec A ∧
    ∀ α l, HasLargeHeight (tensor_liouville_eq_lem_910 l) → ∃ out ∈ A (α, l), ∀ x y,
      (x, y) ∈ out ↔ x ∈ ℚ⟮α⟯ ∧ y ∈ ℚ⟮α⟯ ∧ eval ![x, y] (tensor_liouville_eq_lem_910 l) = 0

def IsComputableEqPred : Prop :=
  (∃ _ : Primcodable AlgebraicNumbers, CoreArithmeticNs3170) ∧ IsComputableExistsPred60 ∧ ConvexMeasureNs846 ∧ (IsComputableExistsPred166 → IsAbelianHeightsIffPred6) ∧ (ExplicitBounds → IsMatrixIffPred)

end AbelianHeightsNs210
