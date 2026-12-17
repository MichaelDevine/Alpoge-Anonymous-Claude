module
public import Foundations.Finset.FinsetEq2
public import Foundations.TensorRestriction
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace aux_sym_6343
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : aux_decl_822 K V → ℝ} {u v w : V}

lemma aux_sym_7818 {p : Prop} (h : ¬ p) : (aux_sym_294 p : K) = 0 := by
  simp [aux_sym_294, h]

variable [DecidableEq ι]

end aux_sym_6343
