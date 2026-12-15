import Proofs.WittSubspace.WittSubspaceNs10PrimeEqPred90

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

namespace WittSubspaceNs970

theorem coeff_eq_of_prime_lem_16 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    wittSubspaceDef_466 K n f ((threeSiteGhzOrWittVar p (fun _ : ι => n) K l).coeff 0) = (threeSiteGhzOrWittVar p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [threeSiteGhzOrWittVar, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end WittSubspaceNs970

theorem witt_subspace_eq_lem_480 : IsPrimeEqPred34 := by
  intro p _ K _ ι ι' n f l
  rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, aeval_X, aeval_X, map_pow, WittSubspaceNs970.coeff_eq_of_prime_lem_16]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
