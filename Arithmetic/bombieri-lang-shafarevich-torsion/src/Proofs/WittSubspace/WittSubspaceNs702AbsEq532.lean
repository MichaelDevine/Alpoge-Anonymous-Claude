import Proofs.WittSubspace.WittSubspaceNs702WittTeichmullerPrime
import Mathlib.RingTheory.WittVector.TeichmullerSeries

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

theorem abs_eq_lem_532 : IsWittTeichmullerPrimeExistsPred2 := by
  intro p _ n x
  cases n with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n =>
    have h := WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff x n
    refine ⟨fun i => ((_root_.frobeniusEquiv _ p).symm ^ i) (x.coeff i), ?_⟩
    convert h using 3
    · ext; simp
    · exact mul_comm _ _

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
