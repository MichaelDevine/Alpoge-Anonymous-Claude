import Mathlib

noncomputable section

open NumberField Height Module Polynomial

namespace Arithmetic2.MilnorWood

def matrixLinearDef_1496 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K) (u : Fin n → K) : K :=
  (Matrix.of fun a i => D a (u i) / u i).det

def PolynomialRingsNs1216 : Prop := ∀ (k K : Type) [Field k] [Algebra k ℂ] [Field K] [Algebra k K] (n d : ℕ)
  (D : Basis (Fin n) K (Derivation k K K)) (y : Fin (d + 2) → K), Function.Injective y → y 0 = 0 → y 1 = 1 →
  FiniteDimensional (IntermediateField.adjoin k (Set.range y)) K → ∀ ε > (0 : ℝ), ∃ (m j : ℕ) (f : K),
    0 < m ∧ (1 - ε) * m ≤ j ∧ f ≠ 0 ∧ ∀ O : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ O) → ∃ u : Fin n → K,
      ((∀ a b, a ≠ b → O.valuation (y a - y b) = 1) → ∀ i, O.valuation (u i) = 1) ∧
        ∀ a, O.valuation (y a ^ j * f) ≤ O.valuation (matrixLinearDef_1496 D u) ^ m

section
variable {F : Type} [Field F] [NumberField F]

def primeSum (S : Set (FinitePlace F)) : ℝ := ∑ᶠ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)

def diffHeight {d : ℕ} (y : Fin d → F) : ℝ := logHeight fun p : Fin d × Fin d => y p.1 - y p.2

def IsFinPlaceAbsExistsPred {d : ℕ} (y : Fin d → F) : Set (FinitePlace F) := {w | ∃ i j a b, i ≠ j ∧ w (y i - y j) < w (y a - y b)}

def ArtinGaloisNs3078 (f : F[X]) (w : FinitePlace F) : Prop := ∃ (a b c : F) (g : F[X]), a ≠ 0 ∧
  g = C c * f.comp (C a * X + C b) ∧ g.Monic ∧ (∀ i, w (g.coeff i) ≤ 1) ∧ w g.discr = 1

end

def PointBounds : Prop := ∀ (d r : ℕ), ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ y : Fin d → F, Function.Injective y →
    diffHeight y ≤ (1 + ε) * (primeSum (IsFinPlaceAbsExistsPred y) + Real.log |(NumberField.discr F : ℝ)|) + B

def IsDiscrFinrankLogExistsPred : Prop := ∀ (d r : ℕ), ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E]
  [NumberField E] [Algebra F E], finrank ℚ F ≤ r → ∀ (f : F[X]) (α : Fin d → E), Function.Injective α →
    f.map (algebraMap F E) = ∏ i, (X - C (α i)) →
      diffHeight α / finrank F E ≤ (1 + ε) * (primeSum {w | ¬ ArtinGaloisNs3078 f w} + Real.log |(NumberField.discr F : ℝ)|) + B

def sum_mem_of_ideal_lem_10 (m : ℤ) : ℝ := ∏ p ∈ m.natAbs.primeFactors, (p : ℝ)

def size (f : ℤ[X]) : ℝ := (f.support.sup fun i => (f.coeff i).natAbs : ℕ)

def discrNatDegAbsDef (f : ℤ[X]) : ℝ :=
  min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * |(f.discr : ℝ)| ^ (1 / (f.natDegree * (f.natDegree - 1)) : ℝ))

def IsInjAbsProdExistsPred : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ y : Fin d → ℤ, Function.Injective y →
  (Finset.univ.gcd fun p : Fin d × Fin d => y p.1 - y p.2) = 1 →
    ∀ a b, |(y a - y b : ℝ)| ≤ B * sum_mem_of_ideal_lem_10 (∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j)) ^ (1 + ε)

def IsDiscrNatDegNormExistsPred4 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * discrNatDegAbsDef f * sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε ∧
    |(f.leadingCoeff : ℝ)| * ‖α - β‖ ≤ B * sum_mem_of_ideal_lem_10 f.leadingCoeff * min |(f.discr : ℝ)| (sum_mem_of_ideal_lem_10 f.discr * √|(f.discr : ℝ)|) *
      sum_mem_of_ideal_lem_10 (f.leadingCoeff * f.discr) ^ ε

def CombinatoricsGraphNs716 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ f : ℤ[X], f.Monic → f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ‖α - β‖ ≤ B * discrNatDegAbsDef f ^ (1 + ε)

def Roth : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ, ∀ q : ℚ, aeval q f ≠ 0 → ‖α - q‖ ≤ ‖α - β‖ →
    c / (discrNatDegAbsDef f * (q.den : ℝ) ^ 2 * (size f * q.den) ^ ε) ≤ ‖α - q‖

def IsMvpolyPolyDiscrExistsPred6 : Prop := ∀ d : ℕ, 3 ≤ d → ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ f : ℤ[X], f.natDegree = d → f.discr ≠ 0 →
  ∀ x y V : ℤ, IsCoprime x y → V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 →
    max |(x : ℝ)| |(y : ℝ)| ^ (d - 2) ≤
      B * sum_mem_of_ideal_lem_10 V * min (sum_mem_of_ideal_lem_10 f.discr) √|(f.discr : ℝ)| * size f ^ (d - 2) * sum_mem_of_ideal_lem_10 (V * f.discr) ^ ε

def IsLogCoeffNatDegExistsPred : Prop := ∀ d : ℕ, 3 ≤ d → ∀ ε > (0 : ℝ), ∃ B : ℝ, ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
  ∀ (x y : ℤ) (H : ℝ), IsCoprime x y → MvPolynomial.eval ![x, y] G ≠ 0 → H = max |(x : ℝ)| |(y : ℝ)| →
    H ^ (d - 2) ≤ B * sum_mem_of_ideal_lem_10 (MvPolynomial.eval ![x, y] G) * L ^ (2 * d - 3) * (H * L) ^ ε

end Arithmetic2.MilnorWood
