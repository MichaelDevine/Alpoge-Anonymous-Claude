module

public import Proofs.Measure.MeasurableMeasureIntegrableEq13

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxNs355
variable {L : Type*} [aux_sym_7861 L] (hm : aux_sym_127 L = 1)
include hm

theorem aux_eq_zero_lem_991 (x : aux_sym_6440 L) : x.aux_sym_2728.aux_sym_181 = 0 := by rw [aux_sym_2728, aux_eq_lem_11344, hm]; ring

theorem aux_eq_lem_14391 (x : aux_sym_6440 L) (c : ℝ) : (x.aux_sym_366 c).aux_sym_2728 = x.aux_sym_2728 := by
  rw [aux_sym_2728, aux_sym_2728, aux_eq_lem_752, aux_eq_lem_11344, hm]; congr 1; ring

theorem aux_eq_lem_9342 (x : aux_sym_6440 L) : x.aux_sym_2728.aux_sym_2728 = x.aux_sym_2728 := aux_eq_lem_14391 hm x _

theorem aux_eq_zero_lem_2153 (c : ℝ) : (const c : aux_sym_6440 L).aux_sym_2728 = 0 := by
  rw [← aux_eq_lem_13215, aux_eq_lem_14391 hm, aux_sym_2728, aux_sym_8397, neg_zero, aux_eq_lem_6083]

theorem aux_eq_lem_6867 (x y : aux_sym_6440 L) : aux_sym_6129 x.aux_sym_2728 y.aux_sym_2728 = aux_sym_6129 x y - x.aux_sym_181 * y.aux_sym_181 := by
  rw [show y.aux_sym_2728 = y.aux_sym_366 (-y.aux_sym_181) from rfl, aux_eq_lem_12527, aux_eq_zero_lem_991 hm, aux_sym_2728, aux_eq_lem_2540]; ring

theorem aux_eq_lem_10909 (x : aux_sym_6440 L) : aux_sym_2804 x.aux_sym_2728 ^ 2 = aux_sym_2804 x ^ 2 - x.aux_sym_181 ^ 2 := by
  rw [← aux_sym_2604, ← aux_sym_2604, aux_eq_lem_6867 hm, sq]

theorem dist_eq_lem_100 (x y : aux_sym_6440 L) : dist x y ^ 2 = dist x.aux_sym_2728 y.aux_sym_2728 ^ 2 + (x.aux_sym_181 - y.aux_sym_181) ^ 2 := by
  rw [dist_lem, dist_lem, aux_eq_lem_10909 hm, aux_eq_lem_10909 hm, aux_eq_lem_6867 hm]; ring

theorem dist_le_lem_184 (x y : aux_sym_6440 L) : dist x.aux_sym_2728 y.aux_sym_2728 ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_eq_lem_100 hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem dist_le_lem_18 (x : aux_sym_6440 L) (c : ℝ) : aux_sym_2804 x.aux_sym_2728 ≤ dist x (const c) := by
  have := dist_le_lem_184 hm x (const c)
  rwa [aux_eq_zero_lem_2153 hm] at this

theorem aux_le_lem_2853 (x : aux_sym_6440 L) : aux_sym_2804 x.aux_sym_2728 ≤ aux_sym_2804 x := dist_le_lem_18 hm x 0

theorem dist_eq_lem_107 (x : aux_sym_6440 L) (c : ℝ) : dist x (const c) ^ 2 = aux_sym_2804 x.aux_sym_2728 ^ 2 + (x.aux_sym_181 - c) ^ 2 := by
  rw [dist_eq_lem_100 hm, aux_eq_zero_lem_2153 hm, aux_eq_lem_12277, hm, mul_one, aux_sym_2804]

theorem dist_le_lem_272 (x y : aux_sym_6440 L) :
    aux_sym_2804 (mid x y).aux_sym_2728 ^ 2 ≤ (aux_sym_2804 x.aux_sym_2728 ^ 2 + aux_sym_2804 y.aux_sym_2728 ^ 2) / 2 - dist x.aux_sym_2728 y.aux_sym_2728 ^ 2 / 4 := by
  have cn := dist_le_lem_306 x y (const ((x.aux_sym_181 + y.aux_sym_181) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_eq_lem_107 hm, dist_eq_lem_107 hm, dist_eq_lem_107 hm,
    dist_eq_lem_100 hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((aux_sym_3431 x y (1 / 2)).aux_sym_181 - (x.aux_sym_181 + y.aux_sym_181) / 2)]

end aux_sym_6440
end aux_sym_4249
