import Proofs.ZMod.ZmodPrimeFinset3

noncomputable section

namespace aux_sym_4781.AuxNs2484
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

variable {T : aux_sym_5167.AuxNs4834} {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}

private theorem _root_.aux_sym_4249.AuxNs4096.aux_sym_7815.AuxNs366.aux_decl_59 {v : Option T.V} {x : aux_sym_7815 (AuxNs1992 T)}
    (hx : x.AuxNs366 (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T v a)) :
    x.AuxNs366 (AuxNs1992.AuxNs331 T m) :=
  hx.mono fun _ h => h.1

theorem AuxNs1676.eval_le_of_option_lem (L : AuxNs1676 T s m dp w ε) (v : Option T.V)
    (x : aux_sym_7815 (AuxNs1992 T))
    (hx : x.AuxNs366 (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T v a))
    (hw : aux_decl_877 x ≤ w) :
    -((3 * (aux_decl_877 x : ℝ) - 2) * ε) ≤ L.slope v (x.eval L.value) := by
  induction x with
  | atom a =>
    have := L.fld_1616 v a hx.1 hx.2
    simp only [aux_decl_877, aux_sym_7815.eval, Nat.cast_one]
    linarith
  | sup x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : aux_decl_877 x + aux_decl_877 y ≤ w := hw
    have := L.aux_sym_2127 v (x ⊓ y) ⟨hx.aux_decl_59, hy.aux_decl_59⟩ hw'
    have := L.fld_1729 v x y
    have := L.eval_fld x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [aux_decl_877, aux_sym_7815.eval, aux_sym_7815.eval_eq_lem_21] at *
    push_cast
    linarith
  | inf x y ihx ihy =>
    obtain ⟨hx, hy⟩ := hx
    have hw' : aux_decl_877 x + aux_decl_877 y ≤ w := hw
    have := L.aux_sym_2127 v (x ⊔ y) ⟨hx.aux_decl_59, hy.aux_decl_59⟩ hw'
    have := L.fld_1729 v x y
    have := L.eval_fld x y
    have := ihx hx (by omega)
    have := ihy hy (by omega)
    simp only [aux_decl_877, aux_sym_7815.eval, aux_sym_7815.eval_eq_lem_45] at *
    push_cast
    linarith

theorem AuxNs1676.eval_le_of_option_lem_2 (L : AuxNs1676 T s m dp w ε) (hε : 0 ≤ ε) (v : Option T.V)
    (x x' : aux_sym_7815 (AuxNs1992 T))
    (hx : x.AuxNs366 (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T v a))
    (hx' : x'.AuxNs366 (fun a => AuxNs1992.AuxNs331 T m a ∧ AuxNs1992.optionDef_36 T v a))
    (hw : aux_decl_877 x + aux_decl_877 x' ≤ w) :
    L.fld_1099 (x.eval L.value) (x'.eval L.value) ≤ 3 * w * ε := by
  have hsup := L.aux_sym_2127 v (x ⊔ x') ⟨hx.aux_decl_59, hx'.aux_decl_59⟩ hw
  have hinf := L.aux_sym_2127 v (x ⊓ x') ⟨hx.aux_decl_59, hx'.aux_decl_59⟩ hw
  have := L.fld_1729 v x x'
  have := L.eval_le_of_option_lem v x hx (by omega)
  have := L.eval_le_of_option_lem v x' hx' (by omega)
  have : ((aux_decl_877 x : ℝ) + aux_decl_877 x') * ε ≤ w * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  simp only [aux_sym_7815.eval_eq_lem_45, aux_sym_7815.eval_eq_lem_21] at hsup hinf
  nlinarith

end aux_sym_4781.AuxNs2484
