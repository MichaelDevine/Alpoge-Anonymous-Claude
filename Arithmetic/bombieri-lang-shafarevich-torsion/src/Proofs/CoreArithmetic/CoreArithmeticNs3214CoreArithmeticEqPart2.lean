import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs42

set_option autoImplicit false
open scoped InnerProductSpace

namespace SmoothHypersurfaces.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_24118 : WittSubspaceNs56 := by
  intro S _ _ h h₁ P P' x x' A A' δ N β hβ
  have K := N.kahler
  have T := N.shift
  have ap : ∀ {X Y : Module.End ℂ S}, X * Y = 0 → ∀ u, X (Y u) = 0 := fun e u => LinearMap.congr_fun e u
  have cm : ∀ {X Y : Module.End ℂ S}, Commute X Y → ∀ u, X (Y u) = Y (X u) := fun e u => LinearMap.congr_fun e.eq u
  have matrix_linear_eq_lem_6810 : ∀ {X Y : Module.End ℂ S}, X * Y + Y * X = 0 → ∀ u, Y (X u) = -X (Y u) := fun e u =>
    eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e u)
  have c0 : ∀ {X Y : Module.End ℂ S}, X * X = 0 → Commute X (X * Y + Y * X) := fun {X Y} e => by
    change X * _ = _ * X
    rw [mul_add, add_mul, ← mul_assoc, e, mul_assoc Y, e, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have mvpoly_poly_eq_lem_1628 := h.comm P (K.derivDef_38 ▸ c0 K.prop_fld_1534)
  have h_eq_hyp_2380 := h.comm P' (K.derivDef_38 ▸ add_comm (P' * P) (P * P') ▸ c0 K.prop_fld_180)
  have cont_deriv_norm_eq_lem_4 := h.comm h.D (c0 h.sq)
  have sp : ∀ u, h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := fun u => LinearMap.congr_fun h.split u
  have lp : ∀ u, P (P' u) + P' (P u) = h.D (h.D' u) + h.D' (h.D u) := fun u => LinearMap.congr_fun K.derivDef_38 u
  have WittSubspaceNs680 : ∀ u, P (h.H u) = 0 ∧ P' (h.H u) = 0 := fun u => by
    have e := congrArg (fun v => RCLike.re ⟪h.H u, v⟫_ℂ) (lp (h.H u))
    simp only [ap h.prop_fld_668, ap h.prop_fld_1782, map_zero, add_zero, inner_zero_right, inner_add_right, ← K.val_fld_26 (h.H u),
      ← K.val_fld_26.symm (h.H u), map_add, inner_self_eq_norm_sq] at e
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖])),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖]))⟩
  have HP : ∀ u, h.H (P u) = 0 := fun u => (cm mvpoly_poly_eq_lem_1628.1 u).symm.trans (WittSubspaceNs680 u).1
  have eA : ∀ u, A u = P (x u) - x (P u) := fun u => LinearMap.congr_fun T.sum_eq_lem_1748 u
  have mvpoly_poly_eq_lem_1986 : h.D β = 0 := hβ ▸ ap h.prop_fld_668 β
  have polynomial_rings_eq_lem_4406 : h.D' β = 0 := hβ ▸ ap h.prop_fld_1782 β
  have polynomial_rings_eq_lem_3516 : P β = 0 := hβ ▸ (WittSubspaceNs680 β).1
  have polynomial_rings_exists_lem_690 : P' β = 0 := hβ ▸ (WittSubspaceNs680 β).2
  have st : ∀ u, P u = 0 → A (h.D u) = 0 → h.D (h.D' (h.G (A u))) = A u ∧ P (h.D' (h.G (A u))) = 0 := fun u p a => by
    have e : A u = P (x u) := by rw [eA, p, map_zero, sub_zero]
    have d : h.D (A u) = 0 := by
      rw [eA, matrix_linear_eq_lem_6810 K.MvpolyPolyStruct142, p, map_zero, neg_zero, map_zero, sub_zero, ← cm T.derivCoeffNatDegDef, matrix_linear_eq_lem_6810 K.MvpolyPolyStruct142, neg_eq_zero, ← e] at a
      exact a
    have s := sp (A u)
    rw [cm cont_deriv_norm_eq_lem_4.2, d, map_zero, map_zero, add_zero, (congrArg h.H e).trans (HP _), zero_add] at s
    refine ⟨s, ?_⟩
    rw [matrix_linear_eq_lem_6810 K.prop_fld_1752, cm mvpoly_poly_eq_lem_1628.2, e, ap K.prop_fld_1534, map_zero, map_zero, neg_zero]
  have t1 : ∀ k, h.term A (k + 1) β = -h.D' (h.G (A (h.term A k β))) := fun k => by
    rw [WittSubspaceLawsNs2.term, pow_succ']
    rfl
  have core_arithmetic_iff_lem_206 : ∀ k, P (h.term A k β) = 0 ∧ A (h.D (h.term A k β)) = 0 := fun k => by
    induction k with
    | zero => exact ⟨polynomial_rings_eq_lem_3516, (congrArg A mvpoly_poly_eq_lem_1986).trans (map_zero A)⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := st _ ih.1 ih.2
      rw [t1, map_neg, map_neg, map_neg, a, b, ap T.prop_fld_1920, neg_zero]
      exact ⟨rfl, rfl⟩
  have r1 : ∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) := fun k => by rw [t1, map_neg, (st _ (core_arithmetic_iff_lem_206 k).1 (core_arithmetic_iff_lem_206 k).2).1]
  have r2 : ∀ k, h.D' (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.sq', neg_zero]
  have matrix_linear_le_lem_238 : ∀ k, h.H (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.prop_fld_1340, neg_zero]
  refine ⟨fun k => ⟨r1 k, ?_, matrix_linear_le_lem_238 k, ?_⟩, ?_⟩
  · cases k with
    | zero => exact polynomial_rings_eq_lem_4406
    | succ k => exact r2 k
  · induction k with
    | zero =>
      change normDef_18 h.D h.D' β ≤ _
      simp [normDef_18, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406]
    | succ k ih =>
      have g := h.abelian_heights_eq_lem_3072 (h.term A (k + 1) β)
      have b := N.bound (h.term A k β)
      have m := mul_le_mul_of_nonneg_left ih N.nonneg
      rw [r1, r2, matrix_linear_le_lem_238, sub_zero, norm_neg, norm_zero] at g
      rw [normDef_18, r1, r2, norm_neg, norm_zero, pow_succ']
      linarith
  obtain ⟨y, hy⟩ : ∃ y, y = x β - h.H (x β) := ⟨_, rfl⟩
  have core_arithmetic_le_lem_1694 : h.H y = 0 := by
    have := congrArg h.H (sp (x β))
    rw [map_add, map_add, ap h.HD, ap h.prop_fld_1340, add_zero, add_zero] at this
    rw [hy, map_sub, this, sub_self]
  have y2 : P' y = 0 := by rw [hy, map_sub, cm T.MvpolyPolyStruct20, polynomial_rings_exists_lem_690, map_zero, (WittSubspaceNs680 _).2, sub_zero]
  have h_val_hyp_172 : A β = P y := by rw [hy, map_sub, eA, polynomial_rings_eq_lem_3516, map_zero, (WittSubspaceNs680 _).1]
  have IsWittSubspaceLtPred50 := sp y
  rw [core_arithmetic_le_lem_1694, zero_add, ← lp, cm h_eq_hyp_2380.2, y2, map_zero, map_zero, zero_add] at IsWittSubspaceLtPred50
  have s := (st β polynomial_rings_eq_lem_3516 ((congrArg A mvpoly_poly_eq_lem_1986).trans (map_zero A))).1
  have n : ⟪h.D' (h.G (A β)), h.D' (h.G (A β))⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [h.adj.symm, s, h_val_hyp_172, ← cm mvpoly_poly_eq_lem_1628.2, ← K.val_fld_26.symm, IsWittSubspaceLtPred50]
  have n' := congrArg RCLike.re n
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at n'
  have o := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (h.H (x β)) (by
    rw [← h.val_fld_5090, core_arithmetic_le_lem_1694, inner_zero_left])
  rw [show y + h.H (x β) = x β by rw [hy, sub_add_cancel]] at o
  have t : h.term A 1 β = -h.D' (h.G (A β)) := t1 0
  rw [t, norm_neg, n']
  linarith

end SmoothHypersurfaces.CoreArithmeticNs3214
