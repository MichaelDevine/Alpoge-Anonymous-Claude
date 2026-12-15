module

public import Proofs.CoreArithmetic.CorollariesMatrixPrimeCard
public import Proofs.CoreArithmetic.CorollariesMatrixZmodEq

@[expose] public section

namespace Corollaries

theorem core_arithmetic_eq_lem_7668 : IsMatrixPrimeCardExistsPred2 :=
  fun p _ G ↦ matrix_zmod_eq_of_prime_lem_6 p G

end Corollaries
