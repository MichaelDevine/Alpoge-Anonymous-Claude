import Proofs.MvPolynomial.MvpolyMatrixDetDefs12
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.General.AuxDefs65
import Proofs.Matrix.MatrixIdealLocalRing7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxStruct24 l} {A : Subring R} {Ψ h_step_17131 S : Set (Fin l → ℤ)} {g t : aux_sym_5046 n R}
theorem Std.aux_le_lem_9319 (σ : Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ (∀ {i j m ν}, AuxNs1361 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → aux_sym_8465 H R :=
  aux_sym_4729.AuxNs5718.aux_sym_68 1 σ.aux_sym_5889 fun _ => aux_sym_4729.AuxNs5718.aux_exists_lem_457 σ.aux_sym_5889 (aux_sym_4729.aux_sym_5566.aux_le_lem_8838 σ)
theorem aux_lem_31256 : subringDef_24 :=
  aux_sym_4729.AuxNs5718.aux_sym_3681 AuxNs1677 (aux_sym_4729.aux_sym_5566.aux_decl_435 aux_sym_4729.AuxNs5718.aux_lem_24470).rel
end aux_sym_6671.aux_sym_5566
