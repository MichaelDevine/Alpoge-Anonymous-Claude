module
public import Foundations.TensorSpectrum.ConvexMeasure16Part2

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : PlacedSiteTensor K V → ℝ} {u v w : V}

lemma core_arithmetic_eq_lem_142 (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by
  simp

end TensorSpectrum
