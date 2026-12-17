import Proofs.MvPolynomial.MvpolyMatrixDet252

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.K
open Finset AuxNs924 Matrix P
variable {s : Sc} {i j k l n : ℕ} {K α β γ δ σ τ υ ι E : Type} [Field K] [AuxNs165 K α] [AuxNs165 K β] [AuxNs165 K γ] [AuxNs165 K δ] [AuxNs165 K E]

namespace aux_sym_360
open Complex
variable {α : Type} [AuxNs165 ℝ α] {f : α → ℂ} {g g' : α → ℝ} [h : aux_sym_360 ℝ s f i]
instance aux_sym_152 : aux_sym_360 ℝ s (fun a => (f a).re) i := ⟨h.c, co h.h (0 : Fin 2)⟩
instance aux_decl_375 : aux_sym_360 ℝ s (fun a => (f a).im) i := ⟨h.c, co h.h (1 : Fin 2)⟩
omit h in
theorem aux_sym_10253 [h : aux_sym_360 ℝ s g i] [h' : aux_sym_360 ℝ s g' j] : aux_sym_360 ℝ s (fun a => (⟨g a, g' a⟩ : ℂ)) (max i j) :=
  ⟨h.up.c, aux_lem_26712 (Fin.forall_fin_two.2 ⟨h.up.h, h'.up.h⟩)⟩
omit h in
instance h_step_44592 [h : aux_sym_360 ℝ s g i] : aux_sym_360 ℝ s (fun a => (g a : ℂ)) i := have : aux_sym_2733 s (aux_decl_368 ℝ α) i := ⟨h.c⟩; (aux_sym_10253 (g' := fun _ => 0)).up
instance aux_decl_166 : aux_sym_360 ℝ s (fun a => star (f a)) (i + 1) := (aux_sym_10253 (g := fun a => (f a).re) (g' := fun a => -(f a).im)).up
instance aux_sym_4629 : aux_sym_360 ℝ s (fun a => starRingEnd ℂ (f a)) (i + 1) := aux_decl_166
instance aux_sym_1914 : aux_sym_360 ℝ s (fun a => normSq (f a)) (i + 2) :=
  (add (h := mul (h := aux_sym_152) (h' := aux_sym_152)) (h' := mul (h := aux_decl_375) (h' := aux_decl_375))).up.aux_decl_314 fun _ => normSq_apply _
instance (priority := 1100) aux_sym_2804 : aux_sym_360 ℝ s (fun a => ‖f a‖ ^ 2) (i + 2) := aux_sym_1914.aux_decl_314 fun _ => (normSq_eq_norm_sq _).symm
omit h
instance h_step_15910 : aux_sym_360 ℝ s Complex.re 0 := aux_sym_152 (h := id')
instance h_step_46155 : aux_sym_360 ℝ s Complex.im 0 := aux_decl_375 (h := id')
instance h_step_24742 : aux_sym_360 ℝ s ofReal 0 := h_step_44592 (h := id')
instance h_step_28450 : aux_sym_360 ℝ s (star : ℂ → ℂ) 1 := aux_decl_166 (h := id')
variable [Fintype σ] [Fintype τ]
instance h_step_53312 {f : α → σ → ℂ} [h : aux_sym_3623 ℝ s f i] : aux_sym_360 ℝ s (fun a => star (f a)) (i + 1) :=
  ⟨h.p.up.c, fun y => (aux_decl_166 (h := aux_sym_387 (h := h.p))).h y.2⟩
instance aux_sym_1771 {f : α → Matrix σ τ ℂ} [h : aux_sym_360 ℝ s f i] : aux_sym_360 ℝ s (fun a => (f a)ᴴ) (i + 1) :=
  aux_decl_68 h.up.c fun x y => aux_decl_166 (h := h.aux_sym_6188 y x)
instance : AuxNs1704 ℝ ℂ ℝ := ⟨fun h h' => (mul (h := h_step_44592 (h := h)) (h' := h')).up.aux_decl_314 fun _ => real_smul⟩
theorem aux_decl_24 {β : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] [AuxNs165 ℝ β] [aux_sym_10572 α] [aux_sym_10572 β] {f : α → β} (h : aux_sym_360 ℂ s f i) [aux_sym_2733 s (aux_decl_368 ℝ α) j] : aux_sym_360 ℝ s f (max i j + 1) :=
  aux_sym_8270 (aux_sym_5 s _ _) (P.aux_decl_24 (s.aux_sym_8675 _) h.up.c (aux_sym_5 s _ _) h.up.h)
end aux_sym_360

end aux_sym_4729.K
