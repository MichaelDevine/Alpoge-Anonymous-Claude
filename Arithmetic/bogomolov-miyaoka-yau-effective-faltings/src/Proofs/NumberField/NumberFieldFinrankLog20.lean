import Proofs.NumberField.NumberFieldFinrankLog19

namespace aux_sym_5167.Flat
open NumberField Module

def AllFieldsAtInternal (A B : ℝ) (C E : ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  aux_sym_4157.ht x ≤ A * aux_sym_4157.finrankIdealLogDef_6 x + B * (Real.log |(discr F : ℝ)| / finrank ℚ F) + C * (1 + Real.log (finrank ℚ F)) ^ E

def SlopeTwoWithInternal (C : ℕ → ℕ) (E : ℕ) : Prop := ∀ t : ℕ, AllFieldsAtInternal (2 + 1 / (t + 1)) (2 + 1 / (t + 1)) (C t) E

def SlopeOneWithInternal (B C E : ℕ → ℕ) : Prop := ∀ t : ℕ, AllFieldsAtInternal (1 + 1 / (t + 1)) (B t) (C t) (E t)

end aux_sym_5167.Flat
