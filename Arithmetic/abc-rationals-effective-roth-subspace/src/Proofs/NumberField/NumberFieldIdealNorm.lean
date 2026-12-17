import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

section

noncomputable section

namespace aux_sym_4781.AuxNs3872

open NumberField

def aux_sym_4393 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ℝ :=
  Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)|

def numberFieldIdealLogDef_7 {F : Type} [Field F] [NumberField F] (I : Ideal (𝓞 F)) : ℝ :=
  ∑ P ∈ (UniqueFactorizationMonoid.normalizedFactors I).toFinset, Real.log (Ideal.absNorm P : ℝ)

def auxDef_10936 {F : Type} [Field F] (X : F) : F := 4 * X / (1 + X) ^ 2

def auxDef_12330 (d : ℕ) : ℕ := 100 * (d + 1) ^ 3

def auxDef_4765 (d r : ℕ) : ℕ := 100 * (auxDef_12330 d + (d + 1) * r ^ 4)

end aux_sym_4781.AuxNs3872
