import Proofs.NumberField.NumberFieldMatrixRingHomEq3
set_option autoImplicit false

open CategoryTheory aux_sym_3085.P.AuxNs104 in
theorem aux_sym_3085.P.tor (aux_sym_7488 : aux_sym_3085.auxDef_8356) (mod : aux_sym_3085.auxDef_229) (aux_sym_7594 : aux_sym_3085.AuxNs6879) (vr : aux_sym_3085.auxDef_5444) (aux_sym_1346 : aux_sym_3085.auxDef_3961) (fin : aux_sym_3085.auxDef_5734) (aux_sym_1184 : aux_sym_3085.auxDef_13933) : aux_sym_3085.auxDef_11570 := by
  intro co ι T D _ _ _ k R β x ξ τ M aux_sym_4494
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, c, θ, h, Λ, u, H, ϑ, f⟩ := aux_sym_3085.P.AuxNs4800.aux_sym_353 mod aux_sym_7594 vr aux_sym_1346 M (IsAlgClosed.lift (R := ℚ) (S := aux_sym_3085.Q) (M := ℂ)).toRingHom
  have d : A.dim ≤ R := aux_sym_8482 ((fin _ _ _ _ _ _ _ _ _ f).2.ge.trans (aux_sym_4494.2 2 two_pos))
  have t := (co R _ k ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ le_rfl d d).2.2.2.2.1.2
  simp only [isOfFinOrder_iff_pow_eq_one] at t
  have r : 2 ≤ R := by have := M.le; omega
  have a : ack 6 (R + 9) ≤ aux_sym_3085.aux_sym_8248 8 (ack 6 (aux_sym_3085.aux_sym_8248 9 R)) :=
    (ack_le_ack le_rfl ((Nat.add_le_add_left (by omega) R).trans (aux_sym_7488.2.1 9 R))).trans ((Nat.le_add_right _ _).trans (aux_sym_7488.2.1 8 _))
  exact ((aux_decl_297 (θ.toAddMonoidHom.comp (aux_sym_3085.up A)) (θ.injective.comp (aux_sym_1184 k A _ c).2.1) h).trans t).trans (Nat.cast_le.2
    (aux_sym_373 ((r.trans (Nat.le_add_right R 9)).trans (lt_ack_right 6 _).le) ((aux_sym_7488.2.2.1 8 _ _ a).trans (aux_sym_7488.2.2.2.2.2 6 R (by omega) r).2) Module.finrank_pos))
