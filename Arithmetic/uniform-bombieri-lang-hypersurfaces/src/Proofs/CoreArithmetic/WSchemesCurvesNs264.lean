import Mathlib

set_option autoImplicit false
namespace UniformPoints2.W
def SchemesCurvesNs264 (k j x : ℕ) : ℕ := (ack k)^[j] x
variable {k k' j j' x x' a b C : ℕ}
theorem core_arithmetic_eq_lem_3654 : SchemesCurvesNs264 k j x = (ack k)^[j] x := rfl
theorem core_arithmetic_eq_lem_15894 : SchemesCurvesNs264 k (j + 1) x = ack k (SchemesCurvesNs264 k j x) := Function.iterate_succ_apply' _ j x
theorem core_arithmetic_le_lem_1770 : SchemesCurvesNs264 k j (SchemesCurvesNs264 k j' x) = SchemesCurvesNs264 k (j + j') x := (Function.iterate_add_apply _ j j' x).symm
theorem core_arithmetic_le_lem_340 : x ≤ SchemesCurvesNs264 k j x := Function.id_le_iterate_of_id_le (fun x => (lt_ack_right k x).le) j x
theorem core_arithmetic_le_lem_1754 (e : k ≤ k') (h : j ≤ j') (h' : x ≤ x') : SchemesCurvesNs264 k j x ≤ SchemesCurvesNs264 k' j' x' := ((ack_mono_right k).iterate_le_of_le (fun y => ack_mono_left y e) j x).trans
  (((ack_mono_right k').iterate j h').trans (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right k' x).le) h x'))
theorem abs_le_lem_2218 : SchemesCurvesNs264 k j x ≤ ack (k + 1) (j + x) := by
  induction j with
  | zero => exact (Nat.zero_add x).symm ▸ (lt_ack_right _ _).le
  | succ n ih =>
    rw [core_arithmetic_eq_lem_15894, Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right _ ih
theorem polynomial_rings_le_lem_14 : 2 ^ x ≤ ack 3 x := by
  have := Nat.one_le_two_pow (n := x)
  rw [ack_three, pow_add]
  omega
theorem matrix_linear_mem_of_mvpoly_poly_lem_134 (e : 6 ≤ k) : (x + 2) ^ (x + 2) ≤ ack k x ∧ 250 ≤ ack k x := by
  have p : SchemesCurvesNs264 3 3 x ≤ ack k x := abs_le_lem_2218.trans (((ack_mono_right 4 (by have := add_lt_ack (4 + 1) x; omega)).trans_eq (ack_succ_succ 4 x).symm).trans
    ((ack_succ_right_le_ack_succ_left 5 x).trans (ack_mono_left x e)))
  have q : 2 * x + 4 ≤ ack 3 x := by
    have := ack_strictMono_left x (show 2 < 3 by omega)
    simp only [ack_two] at this
    omega
  have t : x + 2 ≤ 2 ^ (x + 2) := Nat.lt_two_pow_self.le
  have r : (x + 2) * (x + 2) ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul t t).trans ((pow_add 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos (by omega)).trans polynomial_rings_le_lem_14))
  refine ⟨(Nat.pow_le_pow_left t _).trans ((pow_mul 2 _ _).symm.trans_le ((Nat.pow_le_pow_right two_pos r).trans (polynomial_rings_le_lem_14.trans p))), le_trans ?_ p⟩
  have s : 16 ≤ ack 3 (ack 3 x) := (Nat.pow_le_pow_right two_pos (show 4 ≤ ack 3 x by omega)).trans polynomial_rings_le_lem_14
  exact le_trans (by norm_num) ((Nat.pow_le_pow_right two_pos s).trans polynomial_rings_le_lem_14)
attribute [irreducible] SchemesCurvesNs264
abbrev E := SchemesCurvesNs264 7
abbrev AbelianHeightsNs314 (k j x a : ℕ) : Prop := a ≤ SchemesCurvesNs264 k j x
namespace AbelianHeightsNs314
theorem coreArithmeticDef_56 (h : a ≤ x := by omega) : AbelianHeightsNs314 k j x a := h.trans core_arithmetic_le_lem_340
theorem mono (h : AbelianHeightsNs314 k j x a) (e : j ≤ j' := by norm_num) : AbelianHeightsNs314 k j' x a := h.trans (core_arithmetic_le_lem_1754 le_rfl e le_rfl)
theorem matrix_linear_exists_lem_20 (h : C ≤ SchemesCurvesNs264 k' j' a) (ha : AbelianHeightsNs314 k j x a) (e : k' ≤ k := by omega) : AbelianHeightsNs314 k (j' + j) x C := (h.trans (core_arithmetic_le_lem_1754 e le_rfl ha)).trans_eq core_arithmetic_le_lem_1770
theorem abelian_heights_le_lem_14 (h : a ≤ 250 := by norm_num) (e : 6 ≤ k := by omega) : AbelianHeightsNs314 k (j + 1) x a := (h.trans (matrix_linear_mem_of_mvpoly_poly_lem_134 e).2).trans_eq core_arithmetic_eq_lem_15894.symm
theorem pow (ha : AbelianHeightsNs314 k j x a) (hb : AbelianHeightsNs314 k j x b) (e : 6 ≤ k := by omega) : AbelianHeightsNs314 k (j + 1) x (a ^ b) :=
  ((Nat.pow_le_pow_left (Nat.le_add_right_of_le ha) _).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right_of_le hb)).trans (matrix_linear_mem_of_mvpoly_poly_lem_134 e).1)).trans_eq core_arithmetic_eq_lem_15894.symm
theorem cont_measurable_norm_eq_lem (h : a ≤ (SchemesCurvesNs264 k j x + 2) * (SchemesCurvesNs264 k j x + 2)) (e : 6 ≤ k) : AbelianHeightsNs314 k (j + 1) x a :=
  (h.trans ((pow_two _).symm.trans_le ((Nat.pow_le_pow_right (by omega) (by omega)).trans (matrix_linear_mem_of_mvpoly_poly_lem_134 e).1))).trans_eq core_arithmetic_eq_lem_15894.symm
theorem mul (ha : AbelianHeightsNs314 k j x a) (hb : AbelianHeightsNs314 k j x b) (e : 6 ≤ k := by omega) : AbelianHeightsNs314 k (j + 1) x (a * b) := cont_measurable_norm_eq_lem (Nat.mul_le_mul (Nat.le_add_right_of_le ha) (Nat.le_add_right_of_le hb)) e
theorem add (ha : AbelianHeightsNs314 k j x a) (hb : AbelianHeightsNs314 k j x b) (e : 6 ≤ k := by omega) : AbelianHeightsNs314 k (j + 1) x (a + b) := cont_measurable_norm_eq_lem (by nlinarith) e
theorem computable_eq_lem_30 (ha : AbelianHeightsNs314 k j x a) (h : b ≤ 4 := by omega) (e : 6 ≤ k := by omega) : AbelianHeightsNs314 k (j + 1) x (a + b) := cont_measurable_norm_eq_lem (by nlinarith) e
theorem computable_abs_exists_lem (ha : AbelianHeightsNs314 k j x a) (e : 6 ≤ k := by omega) : AbelianHeightsNs314 k (j + 1) x a.factorial := (Nat.factorial_le_pow a).trans (pow ha ha e)
theorem max (ha : AbelianHeightsNs314 k j x a) (hb : AbelianHeightsNs314 k j x b) : AbelianHeightsNs314 k j x (max a b) := max_le ha hb
theorem abs_le_lem_10 (h : C ≤ SchemesCurvesNs264 k b a) (ha : AbelianHeightsNs314 (k + 1) j x a) (hb : AbelianHeightsNs314 (k + 1) j x b) (e : 5 ≤ k := by omega) : AbelianHeightsNs314 (k + 1) (j + 2) x C :=
  (h.trans (abs_le_lem_2218.trans (ack_mono_right _ (add hb ha)))).trans_eq core_arithmetic_eq_lem_15894.symm
theorem convexMeasureDef_32 (f : ℕ → ℕ) (h : ∀ i, f (i + 1) ≤ SchemesCurvesNs264 k j (f i)) (i : ℕ) : AbelianHeightsNs314 k (j * i) (f 0) (f i) := by
  induction i with
  | zero => exact core_arithmetic_le_lem_340
  | succ i ih => exact (matrix_linear_exists_lem_20 (h i) ih).mono (le_of_eq (by ring))
end AbelianHeightsNs314
example (s : ℕ) : (s + 2) ^ (s + 2) ^ 9 ≤ E (100 ^ 1) s := AbelianHeightsNs314.mono (j := 3) (.pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.pow (.computable_eq_lem_30 .coreArithmeticDef_56) .abelian_heights_le_lem_14))
end UniformPoints2.W
