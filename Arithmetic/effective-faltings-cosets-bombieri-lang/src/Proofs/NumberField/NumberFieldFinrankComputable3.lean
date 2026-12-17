module
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.Computability.Partrec

@[expose] public section

namespace AuxNs3019

open Height Module

def numberFieldFinrankDef_78 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ d J : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    {t : F | logHeight₁ t ≤ J}.encard ≤ B d J

def auxDef_7222 (d J : ℕ) : ℕ := 3 ^ J * (d * (2 ^ (d + 1) * 9 ^ (d * J) + 1) ^ (d + 1))

def auxDef_9945 : Prop := numberFieldFinrankDef_78 auxDef_7222

def computableDef_152 : Prop := Computable₂ auxDef_7222

end AuxNs3019
