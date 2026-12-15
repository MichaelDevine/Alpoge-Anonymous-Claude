import Proofs.WittSubspace.AllDegreesFormWittSubspacePrime
import Proofs.WittSubspace.AllDegreesFormWittSubspaceDvd

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

theorem core_arithmetic_eq_lem_9768 : PrimeCoeffStruct2 := fun _ _ _ P =>
  ⟨fun τ => witt_subspace_prop_of_prime_lem_30 P τ, fun τ τ' h => witt_subspace_eq_of_prime_coeff_lem_2 P τ τ' h⟩

end Arithmetic2.AllDegreesForm
