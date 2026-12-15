import Proofs.CoreArithmetic.CombinatoricsGraphNs334CombinatoricsGraphNs98
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix124
import Proofs.CoreArithmetic.CoreArithmeticUnitPart40

namespace CoreArithmeticNs2522

open Arithmetic2.AbelianHeights CombinatoricsGraphNs334

def witt_subspace_eq_lem_694 (g : ℕ) : ℕ := g * (g + 1) / 2 + 1

def coreArithmeticDef_2564 (g : ℕ) : ℕ :=
  coreArithmeticDef_1530 g + 2 * (2 * witt_subspace_eq_lem_694 g).factorial * ((witt_subspace_eq_lem_694 g).factorial * (witt_subspace_eq_lem_694 g * 2 ^ witt_subspace_eq_lem_694 g))

def coreArithmeticDef_270 (g e : ℕ) : ℕ := coreArithmeticDef_2564 g + 512 * 4 ^ g * e * witt_subspace_eq_lem_694 g * g ^ 2 * (g + 1).factorial

def infPlaceAbsInfPlaceDef (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + M ^ (2 * g * witt_subspace_eq_lem_694 g) +
  4 * ((witt_subspace_eq_lem_694 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (witt_subspace_eq_lem_694 g).factorial) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) +
  M ^ (8 * witt_subspace_eq_lem_694 g) * ((witt_subspace_eq_lem_694 g).factorial * (12 ^ (4 * (g + 1).factorial * g)) ^ witt_subspace_eq_lem_694 g) ^ 4

def coreArithmeticDef_2536 (g M e : ℕ) : ℕ := abelianHeightsDef_44 (coreArithmeticDef_1312 (infPlaceAbsInfPlaceDef g M) (4 * abelianHeightsDef_282 g) 0 (4 ^ g * e))

def coreArithmeticDef_1534 (g N : ℕ) : ℕ := 2 * N ^ 2 * 4 ^ N ^ (2 * g)

def coreArithmeticDef_1120 (g M : ℕ) : ℕ :=
  coreArithmeticDef_1534 g (M * ((g + 1) * ((g + 1) * M ^ 2) ^ g)) * (((g + 1) * M ^ 2) ^ g) ^ M ^ (2 * g)

end CoreArithmeticNs2522
