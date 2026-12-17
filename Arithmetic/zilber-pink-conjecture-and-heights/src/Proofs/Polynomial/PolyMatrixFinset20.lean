import Proofs.MvPolynomial.MvpolyPolyMatrixLt4
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.MvPolynomial.MvpolyPolyMatrix193
import Proofs.MvPolynomial.MvpolyPolyMatrix194
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.AuxNs753
open Matrix Polynomial Finset
section
variable {R : Type} [CommRing R] (n : ℕ)
end
theorem aux_lem_19465 : AuxNs2306 := fun m => by
  obtain ⟨c, l, r, l', h⟩ := aux_sym_4729.W.aux_lem_31730 m
  have := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 l
  have := aux_sym_4729.aux_sym_10314.aux_sym_6738.aux_sym_3724 l'
  exact ⟨c, r, h⟩
end aux_sym_6671.aux_sym_10278.AuxNs753
