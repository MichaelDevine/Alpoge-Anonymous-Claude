module
public import Proofs.NumberField.NumberFieldFinrankIdeal6
public import Proofs.WittVector.WittNumberFieldMvpoly21

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

open aux_sym_4157

def auxDef_4824 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)

def auxDef_10262 (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ q t : ℕ, 3 ≤ q → aux_sym_5167.AuxNs477.numberFieldMvpolyFinrankDef_88 1 q (1 / ((t : ℝ) + 1)) (T q t)

end aux_sym_5167.AuxNs3164.AuxNs3439
