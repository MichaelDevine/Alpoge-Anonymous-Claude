module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Foundations.TensorSpectrum.CompIndicatorPart2
public import Foundations.TensorSpectrum.CombinatoricsGraphNs1028CoreArithmeticNs782Part2
public import Foundations.TensorSpectrum.CoreArithmeticNs226Lt128Part2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Foundations.TensorSpectrum.CompNorm18Part2

@[expose] public section
set_option linter.unusedSectionVars false
namespace CoreArithmeticNs3962
class Val where
  K : Type
  [core_arithmetic_le_lem_4728 : Field K]
  [core_arithmetic_le_lem_2850 : Fintype K]
attribute [instance] Val.core_arithmetic_le_lem_4728 Val.core_arithmetic_le_lem_2850
open Finset TensorSpectrum Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 inj_sum_eq_lem_4 sum_lt_lem_102)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end CoreArithmeticNs3962
