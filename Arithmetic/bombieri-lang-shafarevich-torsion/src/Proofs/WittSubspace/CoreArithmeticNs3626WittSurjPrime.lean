import Proofs.WittSubspace.CoreArithmeticNs3626WittSubspaceEq

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
open Arithmetic2.AllDegreesForm

namespace WittSubspaceNs844

theorem witt_surj_prop_of_prime_lem (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : WittSubspaceNs46 p → WittSubspaceNs46 p) := by
  have h := (WittVector.frobeniusEquiv p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end WittSubspaceNs844

theorem witt_exists_lem : WittSubspaceNs844 := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ConvexMeasureNs106 dep, ∃ x : WittSubspaceNs46 p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (WittSubspaceNs844.witt_surj_prop_of_prime_lem p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3626
