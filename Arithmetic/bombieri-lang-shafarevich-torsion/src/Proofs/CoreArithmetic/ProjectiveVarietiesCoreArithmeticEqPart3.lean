import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194
import Proofs.MatrixLinear.PolynomialRingsNs736DerivSumEq

namespace ProjectiveVarieties

theorem core_arithmetic_eq_lem_12188 : CoreArithmeticStruct364 → IsIdealLinIndepPrimeExistsPred := by
  intro _ N n k E _ _ _ _ P x D p h hx li f hf
  exact PolynomialRingsNs736.ideal_exists_of_prime_lem P x D (fun K _ _ y a b => (h K (algebraMap k K) y ⟨a, b⟩).imp fun w q v m => q.2.ge m) hx li f hf

end ProjectiveVarieties
