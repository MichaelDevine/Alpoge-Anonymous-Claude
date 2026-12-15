module
public import Mathlib
public import Proofs.CombinatoricsGraph.FieldAbsLe292

@[expose] public section

open NumberField
open scoped BigOperators Classical

noncomputable section

namespace AnalyticZeroFree.Field

variable {L : Type*} [Field L] [NumberField L] {κ : Type*} [Fintype κ] [DecidableEq κ]

def matrixMatrixDef_236 (ω : Module.Basis κ ℤ (𝓞 L)) (y : κ → ℤ) : 𝓞 L :=
  ∑ j, y j • ω j

end AnalyticZeroFree.Field
