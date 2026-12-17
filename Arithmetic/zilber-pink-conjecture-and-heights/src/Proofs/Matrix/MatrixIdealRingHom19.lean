import Proofs.Derivation.DerivationMvpolyMatrixEq55
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealRingHomLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.aux_sym_10278
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_6671.aux_sym_6522 (AuxNs4585 aux_sym_3139 of_ideal_ring_hom_lem_14 aux_lem_4758 of_ring_hom_lem_98 aux_le_lem of_prime_lem_49 aux_lem_8855 aux_sym_9612 eq_zero_of_ideal_lem_4)
open aux_sym_7836 (AuxNs4060)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ Λ' : aux_sym_5566.AuxStruct24 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : aux_sym_5046 n A}
  {Z Z' : aux_sym_3583 n A}
variable {U V : aux_sym_8950 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
namespace AuxStruct224
variable (K : AuxStruct224 p H μ) (ok : a.AuxNs149 p H μ ⊤)
include K ok
variable (el : aux_sym_8539) (aux_sym_4847 : mvpolyDetRingHomDef) (w : aux_sym_4396 p W) (aux_sym_4565 : Lift p σ)
include el aux_sym_4847 w aux_sym_4565
end AuxStruct224
theorem aux_lem_8180 (el : aux_sym_8539) (aux_sym_4847 : mvpolyDetRingHomDef) : ringHomDef_80 := aux_sym_6671.aux_sym_6390.AuxNs6651.up ( aux_lem_10517 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w aux_sym_4565 => by
  subst e
  exact ⟨K.aux_sym_4115 ok el aux_sym_4847 w aux_sym_4565, fun _ I => ⟨K.aux_sym_6189 el aux_sym_4847 w aux_sym_4565 I, fun _ _ _ z _ => K.aux_lem_11640 ok I z⟩⟩)
end aux_sym_6671.aux_sym_6390.aux_sym_10278
