module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Foundations.Finset.FinsetSum2
public import Foundations.LinearMap.FinrankLinearMapSubgroup2
public import Foundations.Scheme.SchemeFilterFinset2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Foundations.Finset.FinsetMod10

@[expose] public section
set_option linter.unusedSectionVars false
namespace aux_sym_10863
class Val where
  K : Type
  [aux_sym_7635 : Field K]
  [aux_sym_4725 : Fintype K]
attribute [instance] Val.aux_sym_7635 Val.aux_sym_4725
open Finset aux_sym_6343 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_4844 aux_lt_lem_699)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end aux_sym_10863
