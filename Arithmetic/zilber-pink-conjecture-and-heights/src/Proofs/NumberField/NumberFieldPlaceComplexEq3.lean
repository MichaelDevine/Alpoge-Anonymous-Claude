import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.NumberField.NumberFieldPlaceTrace9

namespace AuxNs288

namespace aux_sym_9369

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma aux_eq_lem_9415 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    complexDef_348 (a * b) = complexDef_348 a * complexDef_348 b := by
  unfold complexDef_348
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg h h'
    simp [hab, not_lt.mpr h.le, not_lt.mpr h'.le]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h.le, h']
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h'.le, h]
  · have hab : 0 < a * b := mul_pos h h'
    simp [hab, h, h']

private lemma aux_sym_5713 (r : ℝ) : complexDef_348 r * complexDef_348 r = 1 := by
  unfold complexDef_348
  split_ifs <;> norm_num

private lemma norm_eq_lem_90 (r : ℝ) : ‖complexDef_348 r‖ = 1 := by
  unfold complexDef_348
  split_ifs <;> simp

theorem eq_of_place_finset_lem (A : Finset {v : InfinitePlace K // v.IsReal}) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : aux_sym_2475 A (x * y) = aux_sym_2475 A x * aux_sym_2475 A y := by
  unfold aux_sym_2475
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul]
  exact aux_eq_lem_9415 _ _ ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)

theorem eq_of_place_finset_lem_3 (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    aux_sym_2475 A x * aux_sym_2475 A x = 1 := by
  unfold aux_sym_2475
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => aux_sym_5713 _

theorem norm_eq_of_place_finset_lem (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    ‖aux_sym_2475 A x‖ = 1 := by
  unfold aux_sym_2475
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => norm_eq_lem_90 _

theorem place_finset_eq_lem (x : K) : aux_sym_2475 (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [aux_sym_2475]

end aux_sym_9369

end AuxNs288
