import Proofs.CoreArithmetic.AllDegreesFormMatrixEq38
import Proofs.CoreArithmetic.AllDegreesFormCoreArithmeticPrime

namespace Arithmetic2.AllDegreesForm

theorem core_arithmetic_eq_lem_11844 : IsFinrankEqPred16 := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.core_arithmetic_le_of_matrix_prime_lem_6 ℓ t X Y, fun ℓ _ _ _ t t' S n h_ne_hyp_304 hn => h.core_arithmetic_eq_of_matrix_prime_lem_2 ℓ t t' S n h_ne_hyp_304 hn,
    fun ℓ y hy => h.core_arithmetic_prop_of_prime_lem_76 ℓ y hy⟩

end Arithmetic2.AllDegreesForm
