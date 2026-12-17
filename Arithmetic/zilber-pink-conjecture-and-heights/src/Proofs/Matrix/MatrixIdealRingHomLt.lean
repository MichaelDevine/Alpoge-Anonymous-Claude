import Proofs.Matrix.MatrixSubmoduleIdeal3
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixRingHomLt
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390.AuxNs4163
open Matrix aux_sym_4504 aux_sym_4504.aux_sym_6424
open aux_sym_7836 (AuxNs4060)
open Lie (AuxNs120)
open aux_sym_5566 (G AuxStruct242 aux_sym_8465)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : aux_sym_5046 n A}
variable {φ : A →+* A} {u : aux_sym_5046 n A}
theorem aux_lt_lem_427 (h : aux_sym_5566.localRingSubringFinsetDef) (h' : aux_sym_5566.localRingRingHomSubringDef) (σ : aux_sym_5566.Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 3) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ aux_sym_3755 H c ∧ aux_sym_10258 H c := by
  obtain ⟨c, c0, κ⟩ := aux_lt_lem_731 h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := local_ring_lem_7 F; have := local_ring_lem_11 F
  obtain ⟨h, b, e⟩ := a Λ F (aux_sym_1707 hp z) p 1 hp.two_le (aux_decl_7 (aux_lem_14268 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (aux_lem_28096 (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
end aux_sym_6671.aux_sym_6390.AuxNs4163
