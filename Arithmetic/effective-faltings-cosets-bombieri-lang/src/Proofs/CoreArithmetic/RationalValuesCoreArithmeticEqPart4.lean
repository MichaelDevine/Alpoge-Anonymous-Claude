import Proofs.CoreArithmetic.RationalValuesCoreArithmetic2590
import Proofs.CoreArithmetic.RationalValuesCoreArithmeticEq
import Proofs.WittSubspace.RationalValuesWittSubspaceEq

namespace Arithmetic2.Deduction.RationalValues

theorem core_arithmetic_eq_lem_15196 : NoRatPairing := core_arithmetic_eq_lem_2658 core_arithmetic_eq_lem_25658 core_arithmetic_eq_lem_24938 schemes_curves_prop_lem_330

theorem core_arithmetic_eq_lem_3120 : ∀ A : ℕ, A = termsConst → RatInjective (24 + 2 * A) :=
  fun A h => witt_subspace_exists_lem_98 A (h ▸ sum_eq_lem_2612)

end Arithmetic2.Deduction.RationalValues
