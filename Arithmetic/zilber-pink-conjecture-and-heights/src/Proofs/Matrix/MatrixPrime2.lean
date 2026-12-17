import Proofs.IntermediateField.IntermediateFieldDerivationMatrix18
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixIdealLocalRing7
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs4060)
open Lie (AuxNs120)
section
variable (p : ℕ) {n l m : ℕ} (H : AuxNs4060 n l) (μ : Fin l → ℤ) (Λ : aux_sym_5566.AuxStruct24 l) {A R : Type} [CommRing A] [CommRing R]
variable (a : AuxStruct76 n m R)
end
def AuxNs3454 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.Y.AuxStruct232) (Q : ∀ (_ : ℕ) {n l : ℕ}, AuxNs4060 n l → (Fin l → ℤ) → aux_sym_5566.AuxStruct24 l → ℕ → Prop) : Prop :=
  aux_sym_5566.AuxNs3516 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c
theorem AuxNs3454.up {h_step_22843 h_step_10426 h_step_18191 : ℕ} {Sₜ h_step_35028 : aux_sym_4729.Y.AuxStruct232} {Q} (h_step_38883 : AuxNs3454 (h_step_10426 := h_step_22843) (Sₜ := h_step_35028) Q) [h_step_33965 : aux_sym_4729.Y.aux_sym_5701 Sₜ h_step_35028 h_step_18191]
    [aux_sym_4729.Y.Le (Nat.add h_step_22843 h_step_18191) h_step_10426] : AuxNs3454 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) Q := aux_sym_6671.aux_sym_5566.AuxNs3516.up h_step_38883
section
variable {p : ℕ} (e : Loc p)
end
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime] (e : aux_sym_6649 D C p)
variable {e}
variable (e)
def AuxNs5550 (h_step_10426 : ℕ) (Sₜ : aux_sym_4729.Y.AuxStruct232) (Q : ∀ {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [Fact p.Prime], aux_sym_6649 D C p → ℕ → Prop) : Prop :=
  ∀ (D : AuxStruct54) (C : D.AuxNs171) (g : AuxStruct292 D C), Top.auxDef_13952 D → aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 D).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 C).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 g).aux_decl_400 (Sₜ)))) h_step_10426 aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : aux_sym_6649 D C p), e.toAuxStruct292 = g → c < p → Q e c
theorem AuxNs5550.up {h_step_22843 h_step_10426 h_step_18191 : ℕ} {Sₜ h_step_35028 : aux_sym_4729.Y.AuxStruct232} {Q} (h_step_38883 : AuxNs5550 (h_step_10426 := h_step_22843) (Sₜ := h_step_35028) Q) [h_step_33965 : aux_sym_4729.Y.aux_sym_5701 Sₜ h_step_35028 h_step_18191]
    [aux_sym_4729.Y.Le (Nat.add h_step_22843 h_step_18191) h_step_10426] : AuxNs5550 (h_step_10426 := h_step_10426) (Sₜ := Sₜ) Q := @fun x0 x1 aux_sym_9368 aux_sym_9616 => (@h_step_38883 x0 x1 aux_sym_9368 aux_sym_9616).lift h_step_33965
def auxDef_1361 : Prop := AuxNs5550 (h_step_10426 := (aux_sym_4729.Y.aux_sym_326 35)) (Sₜ := aux_sym_4729.Y.AuxStruct232.top) fun e c => ∃ Y, aux_sym_7938 e c Y
end aux_sym_6671.aux_sym_4504
