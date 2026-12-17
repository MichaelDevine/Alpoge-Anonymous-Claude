import Proofs.Submodule.SubmoduleLinearMapComplex4

set_option autoImplicit false
open scoped InnerProductSpace

namespace aux_sym_4033.aux_sym_8701

theorem aux_sym_10313 : AuxNs347 := by
  intro S _ _ h h₁ P P' x x' A A' δ N β hβ
  have K := N.kahler
  have T := N.shift
  have ap : ∀ {X Y : Module.End ℂ S}, X * Y = 0 → ∀ u, X (Y u) = 0 := fun e u => LinearMap.congr_fun e u
  have cm : ∀ {X Y : Module.End ℂ S}, Commute X Y → ∀ u, X (Y u) = Y (X u) := fun e u => LinearMap.congr_fun e.eq u
  have aux_sym_5420 : ∀ {X Y : Module.End ℂ S}, X * Y + Y * X = 0 → ∀ u, Y (X u) = -X (Y u) := fun e u =>
    eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e u)
  have c0 : ∀ {X Y : Module.End ℂ S}, X * X = 0 → Commute X (X * Y + Y * X) := fun {X Y} e => by
    change X * _ = _ * X
    rw [mul_add, add_mul, ← mul_assoc, e, mul_assoc Y, e, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have aux_sym_6792 := h.comm P (K.aux_sym_2369 ▸ c0 K.aux_sym_7316)
  have h_step_13564 := h.comm P' (K.aux_sym_2369 ▸ add_comm (P' * P) (P * P') ▸ c0 K.fld_197)
  have aux_sym_10316 := h.comm h.D (c0 h.sq)
  have sp : ∀ u, h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := fun u => LinearMap.congr_fun h.split u
  have lp : ∀ u, P (P' u) + P' (P u) = h.D (h.D' u) + h.D' (h.D u) := fun u => LinearMap.congr_fun K.aux_sym_2369 u
  have aux_sym_6296 : ∀ u, P (h.H u) = 0 ∧ P' (h.H u) = 0 := fun u => by
    have e := congrArg (fun v => RCLike.re ⟪h.H u, v⟫_ℂ) (lp (h.H u))
    simp only [ap h.aux_sym_3495, ap h.fld_2250, map_zero, add_zero, inner_zero_right, inner_add_right, ← K.fld_9 (h.H u),
      ← K.fld_9.symm (h.H u), map_add, inner_self_eq_norm_sq] at e
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖])),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖]))⟩
  have HP : ∀ u, h.H (P u) = 0 := fun u => (cm aux_sym_6792.1 u).symm.trans (aux_sym_6296 u).1
  have eA : ∀ u, A u = P (x u) - x (P u) := fun u => LinearMap.congr_fun T.aux_sym_7428 u
  have aux_sym_8407 : h.D β = 0 := hβ ▸ ap h.aux_sym_3495 β
  have aux_sym_6691 : h.D' β = 0 := hβ ▸ ap h.fld_2250 β
  have aux_sym_5404 : P β = 0 := hβ ▸ (aux_sym_6296 β).1
  have aux_sym_9087 : P' β = 0 := hβ ▸ (aux_sym_6296 β).2
  have st : ∀ u, P u = 0 → A (h.D u) = 0 → h.D (h.D' (h.G (A u))) = A u ∧ P (h.D' (h.G (A u))) = 0 := fun u p a => by
    have e : A u = P (x u) := by rw [eA, p, map_zero, sub_zero]
    have d : h.D (A u) = 0 := by
      rw [eA, aux_sym_5420 K.aux_sym_3815, p, map_zero, neg_zero, map_zero, sub_zero, ← cm T.aux_sym_2727, aux_sym_5420 K.aux_sym_3815, neg_eq_zero, ← e] at a
      exact a
    have s := sp (A u)
    rw [cm aux_sym_10316.2, d, map_zero, map_zero, add_zero, (congrArg h.H e).trans (HP _), zero_add] at s
    refine ⟨s, ?_⟩
    rw [aux_sym_5420 K.fld_2213, cm aux_sym_6792.2, e, ap K.aux_sym_7316, map_zero, map_zero, neg_zero]
  have t1 : ∀ k, h.term A (k + 1) β = -h.D' (h.G (A (h.term A k β))) := fun k => by
    rw [aux_sym_3661.term, pow_succ']
    rfl
  have aux_sym_1850 : ∀ k, P (h.term A k β) = 0 ∧ A (h.D (h.term A k β)) = 0 := fun k => by
    induction k with
    | zero => exact ⟨aux_sym_5404, (congrArg A aux_sym_8407).trans (map_zero A)⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := st _ ih.1 ih.2
      rw [t1, map_neg, map_neg, map_neg, a, b, ap T.fld_2413, neg_zero]
      exact ⟨rfl, rfl⟩
  have r1 : ∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) := fun k => by rw [t1, map_neg, (st _ (aux_sym_1850 k).1 (aux_sym_1850 k).2).1]
  have r2 : ∀ k, h.D' (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.sq', neg_zero]
  have aux_sym_1252 : ∀ k, h.H (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.fld_1705, neg_zero]
  refine ⟨fun k => ⟨r1 k, ?_, aux_sym_1252 k, ?_⟩, ?_⟩
  · cases k with
    | zero => exact aux_sym_6691
    | succ k => exact r2 k
  · induction k with
    | zero =>
      change aux_sym_7789 h.D h.D' β ≤ _
      simp [aux_sym_7789, aux_sym_8407, aux_sym_6691]
    | succ k ih =>
      have g := h.aux_sym_10411 (h.term A (k + 1) β)
      have b := N.bound (h.term A k β)
      have m := mul_le_mul_of_nonneg_left ih N.nonneg
      rw [r1, r2, aux_sym_1252, sub_zero, norm_neg, norm_zero] at g
      rw [aux_sym_7789, r1, r2, norm_neg, norm_zero, pow_succ']
      linarith
  obtain ⟨y, hy⟩ : ∃ y, y = x β - h.H (x β) := ⟨_, rfl⟩
  have aux_sym_2778 : h.H y = 0 := by
    have := congrArg h.H (sp (x β))
    rw [map_add, map_add, ap h.HD, ap h.fld_1705, add_zero, add_zero] at this
    rw [hy, map_sub, this, sub_self]
  have y2 : P' y = 0 := by rw [hy, map_sub, cm T.aux_sym_703, aux_sym_9087, map_zero, (aux_sym_6296 _).2, sub_zero]
  have h_step_28263 : A β = P y := by rw [hy, map_sub, eA, aux_sym_5404, map_zero, (aux_sym_6296 _).1]
  have aux_sym_9215 := sp y
  rw [aux_sym_2778, zero_add, ← lp, cm h_step_13564.2, y2, map_zero, map_zero, zero_add] at aux_sym_9215
  have s := (st β aux_sym_5404 ((congrArg A aux_sym_8407).trans (map_zero A))).1
  have n : ⟪h.D' (h.G (A β)), h.D' (h.G (A β))⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [h.adj.symm, s, h_step_28263, ← cm aux_sym_6792.2, ← K.fld_9.symm, aux_sym_9215]
  have n' := congrArg RCLike.re n
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at n'
  have o := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (h.H (x β)) (by
    rw [← h.fld_2243, aux_sym_2778, inner_zero_left])
  rw [show y + h.H (x β) = x β by rw [hy, sub_add_cancel]] at o
  have t : h.term A 1 β = -h.D' (h.G (A β)) := t1 0
  rw [t, norm_neg, n']
  linarith

end aux_sym_4033.aux_sym_8701
