import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CoreArithmeticEq

namespace CoreArithmeticNs2522

open CombinatoricsGraphNs334

def coreArithmeticDef_1674 (g : ℕ) : ℕ := 4 * coreArithmeticDef_1530 g

def core_arithmetic_eq_lem_4970 (g M : ℕ) : ℕ := coreArithmeticDef_1312 (core_arithmetic_eq_lem_14880 g M) 8 (4 * (g + 1)) (4 ^ g)

def coreArithmeticDef_142 (g M : ℕ) : ℕ := abelianHeightsDef_400 (core_arithmetic_eq_lem_4970 g M) ^ (4 * M ^ 2) *
  (M ^ (8 * (g + 1))) ^ (abelianHeightsDef_650 (core_arithmetic_eq_lem_4970 g M) * (4 * M ^ 2) * 4 ^ g)

def coreArithmeticDef_2858 (g M : ℕ) : ℕ := (coreArithmeticDef_142 g M).factorial

end CoreArithmeticNs2522
