module
public import Mathlib
public import Proofs.NumberField.NumberFieldRingHomAlgHomLe3

@[expose] public section

open NumberField
open scoped BigOperators Classical

noncomputable section

namespace aux_sym_9833.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

def aux_sym_8733 (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) : 𝓞 L :=
  ∑ j, y j • ω j

end aux_sym_9833.Field
