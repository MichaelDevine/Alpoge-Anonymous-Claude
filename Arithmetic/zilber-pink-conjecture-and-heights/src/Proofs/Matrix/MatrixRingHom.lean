import Proofs.Derivation.DerivationMatrixSubmodule5
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
variable {n l p m : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : AuxStruct76 n m R} {x x' : R →+* A} {Y G G' : aux_sym_5046 n A} {φ : A →+* A} {ψ : B →+* B}
theorem aux_lem_22925 {h_step_30131 h_step_30465 : ℕ} {h_step_29970 h_step_17813 : aux_sym_4729.Y.AuxStruct232} {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → Prop} (h : AuxNs3454 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : AuxNs3454 (h_step_10426 := h_step_30465) (Sₜ := h_step_17813) fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : AuxNs3454 (h_step_10426 := (Nat.mul 30 (Nat.add (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131) h_step_30465))) (Sₜ := (h_step_29970).aux_decl_400 (h_step_17813)) fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let (.intro (b := _) c ⟨c0, a⟩) := h n l H s
  let (.intro (b := _) c' ⟨_, b⟩) := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
end aux_sym_6671.aux_sym_4504.aux_sym_6424
