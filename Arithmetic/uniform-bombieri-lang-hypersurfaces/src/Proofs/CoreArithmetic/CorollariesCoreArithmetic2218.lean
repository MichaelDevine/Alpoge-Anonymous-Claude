module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart40

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_2218 (c γ : ℕ) (hO : FinrankPrimeStruct2 c γ) :
    FinrankPrimeStruct6 c γ :=
  abelian_heights_prop_lem_372 c γ hO core_arithmetic_eq_lem_21084 core_arithmetic_eq_lem_7366

theorem core_arithmetic_prop_lem_2336 (c γ : ℕ) (hO : FinrankPrimeStruct2 c γ)
    (hE : FinrankPrimeStruct30 c γ) : FinrankPrimeStruct14 c γ :=
  abelian_heights_prop_lem_40 c γ hO hE core_arithmetic_eq_lem_3550 core_arithmetic_eq_lem_21084
    core_arithmetic_eq_lem_7366 core_arithmetic_eq_lem_19384 core_arithmetic_eq_lem_22968
    core_arithmetic_eq_lem_2560

end Corollaries
