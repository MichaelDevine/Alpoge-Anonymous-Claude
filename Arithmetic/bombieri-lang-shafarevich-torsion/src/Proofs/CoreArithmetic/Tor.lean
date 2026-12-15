import Proofs.CoreArithmetic.CoreArithmeticNs2808Move
set_option autoImplicit false

open CategoryTheory CanonicalHeights.P.WittSubspaceNs24 in
theorem CanonicalHeights.P.tor (core_arithmetic_eq_lem_17394 : CanonicalHeights.IsMatrixLinearLePred100) (mod : CanonicalHeights.ArtinGaloisStruct8) (galois_mem_lem_4 : CanonicalHeights.CoreArithmeticNs4000) (vr : CanonicalHeights.IsSchemesCurvesExistsPred78) (schemes_curves_eq_lem_420 : CanonicalHeights.IsAbelianHeightsExistsPred80) (fin : CanonicalHeights.IsMvpolyPolyMatrixEventuallyPred) (mvpolyPolySuppDef_10 : CanonicalHeights.IsInjExistsPred36) : CanonicalHeights.IsFinrankNcardAbsLePred8 := by
  intro co ι T D _ _ _ k R β x ξ τ M artin_galois_mem_lem_526
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, c, θ, h, Λ, u, H, ϑ, f⟩ := CanonicalHeights.P.CoreArithmeticNs2808.polynomialRingsDef_42 mod galois_mem_lem_4 vr schemes_curves_eq_lem_420 M (IsAlgClosed.lift (R := ℚ) (S := CanonicalHeights.Q) (M := ℂ)).toRingHom
  have d : A.dim ≤ R := det_eq_lem_278 ((fin _ _ _ _ _ _ _ _ _ f).2.ge.trans (artin_galois_mem_lem_526.2 2 two_pos))
  have t := (co R _ k ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ ⟨@Grp.mk _ _ _ A.toOver A.grp, A.proper, A.integral⟩ le_rfl d d).2.2.2.2.1.2
  simp only [isOfFinOrder_iff_pow_eq_one] at t
  have r : 2 ≤ R := by have := M.le; omega
  have a : ack 6 (R + 9) ≤ CanonicalHeights.absDef_436 8 (ack 6 (CanonicalHeights.absDef_436 9 R)) :=
    (ack_le_ack le_rfl ((Nat.add_le_add_left (by omega) R).trans (core_arithmetic_eq_lem_17394.2.1 9 R))).trans ((Nat.le_add_right _ _).trans (core_arithmetic_eq_lem_17394.2.1 8 _))
  exact ((count_2 (θ.toAddMonoidHom.comp (CanonicalHeights.up A)) (θ.injective.comp (mvpolyPolySuppDef_10 k A _ c).2.1) h).trans t).trans (Nat.cast_le.2
    (abelian_heights_le_lem_14 ((r.trans (Nat.le_add_right R 9)).trans (lt_ack_right 6 _).le) ((core_arithmetic_eq_lem_17394.2.2.1 8 _ _ a).trans (core_arithmetic_eq_lem_17394.2.2.2.2.2 6 R (by omega) r).2) Module.finrank_pos))
