import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace Complex

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private lemma witt_subspace_eq_lem_2018 (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsZetaLseriesLtPred (a * b) = IsZetaLseriesLtPred a * IsZetaLseriesLtPred b := by
  unfold IsZetaLseriesLtPred
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with h' | h'
  · have hab : 0 < a * b := mul_pos_of_neg_of_neg h h'
    simp [hab, not_lt.mpr h.le, not_lt.mpr h'.le]
  · have hab : a * b < 0 := mul_neg_of_neg_of_pos h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h.le, h']
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg h h'
    simp [not_lt.mpr hab.le, not_lt.mpr h'.le, h]
  · have hab : 0 < a * b := mul_pos h h'
    simp [hab, h, h']

private lemma inf_place_lt_lem_8 (r : ℝ) : IsZetaLseriesLtPred r * IsZetaLseriesLtPred r = 1 := by
  unfold IsZetaLseriesLtPred
  split_ifs <;> norm_num

private lemma inf_place_norm_ne_zero_lem (r : ℝ) : ‖IsZetaLseriesLtPred r‖ = 1 := by
  unfold IsZetaLseriesLtPred
  split_ifs <;> simp

theorem witt_subspace_eq_of_inf_place_lem_12 (A : Finset {v : InfinitePlace K // v.IsReal}) {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) : infPlaceProdInfPlaceDef A (x * y) = infPlaceProdInfPlaceDef A x * infPlaceProdInfPlaceDef A y := by
  unfold infPlaceProdInfPlaceDef
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [map_mul]
  exact witt_subspace_eq_lem_2018 _ _ ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy)

theorem witt_subspace_eq_of_inf_place_lem_18 (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    infPlaceProdInfPlaceDef A x * infPlaceProdInfPlaceDef A x = 1 := by
  unfold infPlaceProdInfPlaceDef
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun v _ => inf_place_lt_lem_8 _

theorem norm_eq_of_inf_place_lem (A : Finset {v : InfinitePlace K // v.IsReal}) {x : K} (hx : x ≠ 0) :
    ‖infPlaceProdInfPlaceDef A x‖ = 1 := by
  unfold infPlaceProdInfPlaceDef
  rw [norm_prod]
  exact Finset.prod_eq_one fun v _ => inf_place_norm_ne_zero_lem _

theorem inf_place_eq_lem_6 (x : K) : infPlaceProdInfPlaceDef (∅ : Finset {v : InfinitePlace K // v.IsReal}) x = 1 := by
  simp [infPlaceProdInfPlaceDef]

end ZetaLSeriesNs44

end Deduction
