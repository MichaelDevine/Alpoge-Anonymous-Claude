import Proofs.NumberField.NumberFieldPlaceLaurent5

noncomputable section

open NumberField Module MeasureTheory
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962

variable {F : Type} [Field F]

def IsPluriform2 (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) : Prop := (∀ n < 0, η.coeff n = 0) ∧
  η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def auxDef_13581 (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (v : AbsoluteValue F ℝ) : Prop :=
  ∀ O : ValuationSubring F⸨X⸩, (∀ a, algebraMap F F⸨X⸩ a ∈ O ↔ v a ≤ 1) → ∃ u ∈ Subfield.closure (A : Set F⸨X⸩),
    O.valuation η ≤ O.valuation (LaurentSeries.derivative F u / u) ^ m

def HasUnitMass2 (m : ℕ) (A : Subalgebra F F⸨X⸩) (η : F⸨X⸩) (σ : F →+* ℂ) : Prop := ∃ φ a b : A, b ≠ 0 ∧
  b.1 * η = a.1 * LaurentSeries.derivative F φ.1 ^ m ∧
    ∫⁻ T : ℂ, ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ ∧ x φ = T}, ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) ≤ 1

def FormsLe2 [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, IsPluriform2 m A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 m A (η v) σ) →
    (∀ v, IsPluriform2 m A (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ auxDef_13581 m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def aux_sym_383 (A : Subalgebra F F⸨X⸩) (E : Type) [Field E] [Algebra F E] : Subalgebra E E⸨X⸩ :=
  Algebra.adjoin E ((fun y : F⸨X⸩ => y.map (algebraMap F E)) '' A)

def numberFieldPlaceLaurentDef_5 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve2 g A →
  (∀ w ∉ S, AuxNs919 g A w.1) → ∀ m : ℕ, 0 < m → FormsLe2 m (aux_sym_383 A E) (m * finrank F E *
    ((1 + ε) * (primeSum_2 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end aux_sym_5167.aux_sym_7962
