module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Computability.Partrec

@[expose] public section

namespace Corollaries

open Height Module

def IsLogHeightFinrankNcardLePred (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d J : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def abelianHeightsDef_456 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

def IsAbelianHeightsEqPred818 : Prop := IsLogHeightFinrankNcardLePred abelianHeightsDef_456

def IsComputableEqPred124 : Prop := Computable₂ abelianHeightsDef_456

end Corollaries
