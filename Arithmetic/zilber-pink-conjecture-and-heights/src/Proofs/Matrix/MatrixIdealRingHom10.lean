import Proofs.Derivation.DerivationMatrixDet46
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
variable {s : ℤ} {c : A} {u : aux_sym_5046 n A} {ν : Fin l → ℤ}
theorem aux_lem_1148 : ringHomDef_125 := aux_sym_6671.aux_sym_6390.AuxNs6651.up ( aux_lem_10517 fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w aux_sym_4565 _ I _ _ _ _ _ P h_step_53607 f =>
  ⟨K.aux_eq_lem_1376 I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.exists_of_ring_hom_lem_3 I.ok.1 P I.ok.2.2 f q w.2.1 (aux_sym_8770 (mem_span_singleton_self _) (aux_exists_lem_571 w) (of_ring_hom_lem_98 h_step_53607 aux_sym_4565)) h).2⟩)
end aux_sym_6671.aux_sym_6390.aux_sym_10278
