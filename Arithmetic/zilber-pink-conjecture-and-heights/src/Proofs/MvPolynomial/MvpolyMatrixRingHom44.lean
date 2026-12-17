import Proofs.MvPolynomial.MvpolyPowerSeriesLaurent3
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54 MvPolynomial
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p) {M : ℕ} (N : ℕ) (a a' : AuxNs6498.AuxStruct121 e.w C e.s M)
  (κ : aux_sym_5046 D.n (aux_sym_1633 p)) {A : Type} [CommRing A] (j : e.W →+* A)
def auxDef_12291 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 34)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e _ => aux_decl_714 e
end aux_sym_6671.aux_sym_4504
