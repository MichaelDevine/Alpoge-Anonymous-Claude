import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace ExplicitBounds.WittSubspaceComplexNs

open NumberField

def logNorm {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def idealNormIdealLogDef_6 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def polynomialRingsDef_970 {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def abelianHeightsDef_740 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def wittSubspaceDef_410 (d r : ℕ) : ℕ := 100 * (abelianHeightsDef_740 d + (d + 1) * r ^ 4)

end ExplicitBounds.WittSubspaceComplexNs
