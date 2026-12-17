import Proofs.MvPolynomial.MvpolyPolyMatrix162
import Proofs.General.AuxLeLemmas208

set_option autoImplicit false
namespace aux_sym_3620.U
open aux_sym_9078

theorem aux_sym_3750 (key : aux_sym_4376) (lv : AuxNs4880) (par : AuxNs3165) (down : AuxNs5791) (aux_sym_8235 : AuxNs6788) (aux_sym_8673 : auxDef_13030) (cut : AuxNs4361) (good : auxDef_1748) (aux_sym_1062 : auxDef_11985) (aux_sym_6077 : aux_sym_8464) :
    aux_sym_4729.B.auxDef_2501 := fun g M hM hd => by
  obtain ⟨bM, aux_sym_3479⟩ := aux_le_lem_9838 hM hd
  obtain ⟨aux_sym_7933, eq, -⟩ := aux_sym_8673.1 g M 0 hM hd
  have aux_sym_8407 : E 1 M ≤ aux_sym_10288 M := (aux_sym_5133 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := aux_sym_8235 g M _ (fun e => ack 6 (e + M + 40)) aux_sym_7933 eq ((bM.E 1).mono aux_sym_8407)
    ((aux_sym_10407 bM (Le.pow (Le.aux_decl_256 le_rfl) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_3479)))).trans aux_sym_8407)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (aux_lem_8055 key lv par down aux_sym_8673 hM hd)
  have aux_sym_1573 := good g M hM hd
  have t' := aux_sym_6077 g M _ (aux_sym_8093 _ (aux_sym_1573.low.trans aux_sym_1573.le.1)) (aux_sym_1062 g M _ aux_sym_1573)
  rw [aux_eq_lem_9873, aux_eq_lem_9873] at t'
  refine ⟨aux_sym_7933, t', fun δ V hc => ?_⟩
  obtain ⟨a, b, c⟩ := t δ V hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[aux_sym_10288 M + 2] (δ + aux_sym_10288 M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ aux_sym_10288 M := (aux_le_lem_6896 1 M).trans aux_sym_8407
    have it : ∀ y, aux_sym_6058 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_step_41716 my n => by
      induction n with
      | zero => exact A.aux_decl_256 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.aux_sym_10280 h_step_41716 (A.aux_sym_241 h_step_41716 (Le.add (Le.add (Le.aux_decl_256 ih) (Le.aux_decl_256 (A.aux_decl_256 my))) Le.aux_sym_373)).aux_lem_217
    have my : M ≤ δ + aux_sym_10288 M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.aux_sym_241 (bM.mono my) (Le.pow (Le.aux_decl_256 (it _ (bM.mono my) my (aux_sym_10288 M + 2))) (Le.aux_sym_373 (a := 2)))
    refine h1.trans ?_
    have aux_sym_3409 : aux_sym_6058 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have h_step_36404 : A 0 (δ + M) 3 (aux_sym_10288 M) := (A.aux_sym_241 aux_sym_3409 (Le.add (Le.aux_decl_256 (A.aux_decl_256 (Nat.le_add_left M δ))) Le.aux_sym_373)).aux_lem_217
    have h2 : A 0 (δ + M) 5 (δ + aux_sym_10288 M + 1 + (5 * (aux_sym_10288 M + 2) + 2)) :=
      A.aux_sym_241 aux_sym_3409 (Le.add (Le.add (Le.add (Le.aux_decl_256 (A.aux_decl_256 (Nat.le_add_right δ M))) (Le.aux_decl_256 h_step_36404)) Le.aux_sym_373)
        (Le.add (Le.mul Le.aux_sym_373 (Le.add (Le.aux_decl_256 h_step_36404) Le.aux_sym_373)) Le.aux_sym_373))
    generalize δ + aux_sym_10288 M + 1 + (5 * (aux_sym_10288 M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := aux_sym_3409; omega⟩
    rw [hw] at h2 ⊢
    refine aux_le_lem_1387 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (aux_le_lem_1387 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  replace n := (Nat.le_self_pow two_ne_zero _).trans n
  have aux_sym_3409 : aux_sym_6058 (δ + M) := bM.mono (Nat.le_add_left _ _)
  have m1 : A 2 (δ + M) 1 (M ^ (2 * g)) := (aux_sym_10407 bM (Le.pow (Le.aux_decl_256 le_rfl) (Le.mul Le.aux_sym_373 (Le.aux_decl_256 aux_sym_3479)))).trans ((aux_sym_5133 1 M).trans
    ((ack_le_ack (show 5 ≤ 7 by norm_num) le_rfl).trans (aux_le_lem_1387 7 (le_trans (by omega) (add_lt_ack (7 + 1) (δ + M)).le))))
  refine ⟨a, b.trans (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 3))), fun W hW => ?_⟩
  obtain ⟨𝒢, g1, g2⟩ := cut g M _ _ W aux_sym_7933 (A.aux_sym_7269 aux_sym_3409) m1 (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 1))) hW.1 (c W hW)
  exact ⟨𝒢, fun P p => ⟨(g1 P p).1.imp fun _ h => ⟨h.1.trans (A.aux_decl_150 aux_sym_3409 le_rfl), h.2⟩, (g1 P p).2⟩, g2⟩

end aux_sym_3620.U
