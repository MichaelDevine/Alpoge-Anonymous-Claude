import Proofs.Finset.FinsetListOption

namespace aux_sym_5167.E.AuxNs3967.aux_sym_8188
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_lem_24845 : optionEvalDef := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.aux_sym_10867 v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) ∧ y.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) := hx
    have hw' : aux_decl_877 x + aux_decl_877 y ≤ w := hw
    have h_step_6258 : (aux_sym_7815.inf x y).AuxNs366 (aux_sym_6738.AuxNs149 T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.AuxNs366 (aux_sym_6738.AuxNs149 T m) ∧ y.AuxNs366 (aux_sym_6738.AuxNs149 T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (aux_sym_7815.inf x y) h_step_6258 hw'
    have hs := L.aux_sym_9525 v x y
    have h_step_8510 := L.eval_fld_2 x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((aux_decl_877 x + aux_decl_877 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) ∧ y.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) := hx
    have hw' : aux_decl_877 x + aux_decl_877 y ≤ w := hw
    have h_step_6258 : (aux_sym_7815.sup x y).AuxNs366 (aux_sym_6738.AuxNs149 T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.AuxNs366 (aux_sym_6738.AuxNs149 T m) ∧ y.AuxNs366 (aux_sym_6738.AuxNs149 T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (aux_sym_7815.sup x y) h_step_6258 hw'
    have hs := L.aux_sym_9525 v x y
    have h_step_8510 := L.eval_fld_2 x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((aux_decl_877 x + aux_decl_877 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith

theorem aux_lem_27313 : auxDef_6924 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have h_step_6258 : ∀ y : aux_sym_7815 (aux_sym_6738 T), y.AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T v a) → y.AuxNs366 (aux_sym_6738.AuxNs149 T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (aux_sym_7815.sup x x') (⟨h_step_6258 x hx, h_step_6258 x' hx'⟩ : x.AuxNs366 (aux_sym_6738.AuxNs149 T m) ∧ x'.AuxNs366 (aux_sym_6738.AuxNs149 T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (aux_sym_7815.inf x x') (⟨h_step_6258 x hx, h_step_6258 x' hx'⟩ : x.AuxNs366 (aux_sym_6738.AuxNs149 T m) ∧ x'.AuxNs366 (aux_sym_6738.AuxNs149 T m)) hw
  have hs := L.aux_sym_9525 v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((aux_decl_877 x : ℝ) + (aux_decl_877 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith

end aux_sym_5167.E.AuxNs3967.aux_sym_8188
