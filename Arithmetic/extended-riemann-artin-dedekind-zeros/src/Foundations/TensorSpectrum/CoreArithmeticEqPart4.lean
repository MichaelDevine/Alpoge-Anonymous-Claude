module
public import Foundations.TensorSpectrum.CoreArithmeticEqPart3
public import Foundations.TensorSpectrum.TensorRestricts
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace TensorSpectrum
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : PlacedSiteTensor K V → ℝ} {u v w : V}

lemma core_arithmetic_eq_zero_lem_742 {p : Prop} (h : ¬ p) : (propIndicator p : K) = 0 := by
  simp [propIndicator, h]

variable [DecidableEq ι]

end TensorSpectrum
