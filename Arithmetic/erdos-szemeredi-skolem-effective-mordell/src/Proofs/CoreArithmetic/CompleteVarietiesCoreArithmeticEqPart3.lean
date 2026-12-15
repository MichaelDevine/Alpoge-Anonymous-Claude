module
public import Proofs.CoreArithmetic.CoreArithmeticNs2212CoreArithmetic2216
public import Proofs.CoreArithmetic.CoreArithmeticNs2212SumLeSupp
public import Proofs.CoreArithmetic.CoreArithmeticNs2212CoreArithmeticEq

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open CoreArithmeticNs2212

theorem core_arithmetic_eq_lem_9826 : CoreArithmeticNs2212 := fun _ hW hU hS =>
  ⟨fun h =>
    ⟨core_arithmetic_prop_lem_2216 hW hU hS h, core_arithmetic_prop_lem_3850 hW hU hS h⟩,
    core_arithmetic_eq_lem_13216⟩

end Arithmetic2.CompleteVarieties
