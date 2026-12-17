import Proofs.Valuation.ValuationMatrixDet9
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixPrime2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.X
open Matrix AuxStruct54 K aux_sym_6424 IsLocalRing
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 AuxStruct121 Over auxDef_8790)
open aux_sym_7836 (aux_sym_3395)
abbrev AuxNs3010 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.Y.AuxStruct232) (P : aux_sym_2723) : Prop := AuxNs5550 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) fun e _ => P e
theorem AuxNs3010.up {h_step_22843 h_step_10426 h_step_18191 : ℕ} {Sₜ h_step_35028 : aux_sym_4729.Y.AuxStruct232} {P} (h_step_38883 : AuxNs3010 (h_step_10426 := h_step_22843) (Sₜ := h_step_35028) P) [h_step_33965 : aux_sym_4729.Y.aux_sym_5701 Sₜ h_step_35028 h_step_18191]
    [aux_sym_4729.Y.Le (Nat.add h_step_22843 h_step_18191) h_step_10426] : AuxNs3010 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) P := aux_sym_6671.aux_sym_4504.AuxNs5550.up h_step_38883
theorem AuxNs3010.aux_decl_400 {h_step_30131 h_step_30465 : ℕ} {h_step_29970 h_step_17813 : aux_sym_4729.Y.AuxStruct232} {P Q : aux_sym_2723} (a : AuxNs3010 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) P) (b : AuxNs3010 (h_step_10426 := h_step_30465) (Sₜ := h_step_17813) Q) : AuxNs3010 (h_step_10426 := (Nat.mul 30 (Nat.add (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131) h_step_30465))) (Sₜ := (h_step_29970).aux_decl_400 (h_step_17813)) fun e => P e ∧ Q e := fun D C g s =>
  let (.intro (b := _) c ⟨h, u⟩) := a D C g s; let (.intro (b := _) c' ⟨_, v⟩) := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem AuxNs3010.mono {h_step_30131 : ℕ} {h_step_29970 : aux_sym_4729.Y.AuxStruct232} {P Q : aux_sym_2723} (a : AuxNs3010 (h_step_10426 := h_step_30131) (Sₜ := h_step_29970) P) (h : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p), P e → Q e) : AuxNs3010 (h_step_10426 := (Nat.mul 30 (Nat.add (aux_sym_4729.Y.aux_sym_326 1) h_step_30131))) (Sₜ := h_step_29970) Q :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem aux_lt_lem_1008 : AuxNs3010 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 1)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
end
variable {D : AuxStruct54} {𝒞 : D.AuxNs171} {p : ℕ}
variable {L L' M d d' : ℕ} {α β : aux_sym_5046 D.n ℚ} {y y' : aux_sym_3583 D.n ℝ} {γ : aux_sym_5527 D.n}
variable [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {a : AuxStruct121 e.w 𝒞 e.s L} {b : AuxStruct121 e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : AuxStruct153 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : aux_sym_3628 e}
variable (h3 : 3 < p)
include h3
end aux_sym_6671.aux_sym_4504.X
