module

public import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440
open aux_sym_10020 AuxNs355
variable {L : Type*} [aux_sym_7861 L] (hm : aux_sym_127 L = 1)
include hm

theorem aux_eq_zero_lem_991 (x : aux_sym_6440 L) : x.aux_sym_2728.aux_sym_181 = 0 := by
  rw [aux_sym_6440.aux_sym_2728, aux_eq_lem_11344, hm]; ring

theorem aux_eq_lem_14391 (x : aux_sym_6440 L) (c : ℝ) : (x.aux_sym_366 c).aux_sym_2728 = x.aux_sym_2728 := by
  simp only [aux_sym_6440.aux_sym_2728, aux_eq_lem_752, aux_eq_lem_11344, hm]
  congr 1; ring

theorem aux_eq_lem_9342 (x : aux_sym_6440 L) : x.aux_sym_2728.aux_sym_2728 = x.aux_sym_2728 := by
  show x.aux_sym_2728.aux_sym_366 (-x.aux_sym_2728.aux_sym_181) = x.aux_sym_2728
  rw [aux_eq_zero_lem_991 hm, neg_zero, aux_eq_lem_6083]

theorem aux_eq_zero_lem_2153 (c : ℝ) : (const c : aux_sym_6440 L).aux_sym_2728 = 0 := by
  rw [aux_sym_6440.aux_sym_2728, aux_eq_lem_12277, hm, ← aux_eq_lem_13215, aux_eq_lem_752,
    show c + -(c * 1) = 0 by ring, aux_eq_lem_6083]

theorem aux_eq_lem_6867 (x y : aux_sym_6440 L) : aux_sym_6129 x.aux_sym_2728 y.aux_sym_2728 = aux_sym_6129 x y - x.aux_sym_181 * y.aux_sym_181 := by
  simp only [aux_sym_6440.aux_sym_2728, aux_eq_lem_2540, aux_eq_lem_12527, aux_eq_lem_11344, hm]
  ring

theorem aux_eq_lem_10909 (x : aux_sym_6440 L) : aux_sym_2804 x.aux_sym_2728 ^ 2 = aux_sym_2804 x ^ 2 - x.aux_sym_181 ^ 2 := by
  rw [← aux_sym_2604, ← aux_sym_2604, aux_eq_lem_6867 hm]; ring

theorem dist_eq_lem_100 (x y : aux_sym_6440 L) :
    dist x y ^ 2 = dist x.aux_sym_2728 y.aux_sym_2728 ^ 2 + (x.aux_sym_181 - y.aux_sym_181) ^ 2 := by
  rw [dist_lem, dist_lem, aux_eq_lem_10909 hm, aux_eq_lem_10909 hm, aux_eq_lem_6867 hm]; ring

theorem dist_le_lem_184 (x y : aux_sym_6440 L) : dist x.aux_sym_2728 y.aux_sym_2728 ≤ dist x y := by
  have := dist_eq_lem_100 hm x y
  nlinarith [dist_nonneg (x := x.aux_sym_2728) (y := y.aux_sym_2728), dist_nonneg (x := x) (y := y),
    sq_nonneg (x.aux_sym_181 - y.aux_sym_181)]

theorem dist_le_lem_18 (x : aux_sym_6440 L) (c : ℝ) : aux_sym_2804 x.aux_sym_2728 ≤ dist x (const c) := by
  have h := dist_le_lem_184 hm x (const c)
  rw [aux_eq_zero_lem_2153 hm] at h
  exact h

theorem aux_le_lem_2853 (x : aux_sym_6440 L) : aux_sym_2804 x.aux_sym_2728 ≤ aux_sym_2804 x := by
  have h := dist_le_lem_18 hm x 0
  rw [← aux_eq_lem_13215, aux_eq_lem_6083] at h
  exact h

theorem dist_eq_lem_107 (x : aux_sym_6440 L) (c : ℝ) :
    dist x (const c) ^ 2 = aux_sym_2804 x.aux_sym_2728 ^ 2 + (x.aux_sym_181 - c) ^ 2 := by
  rw [dist_eq_lem_100 hm, aux_eq_zero_lem_2153 hm, aux_eq_lem_12277, hm, mul_one]
  rfl

theorem dist_le_lem_272 (x y : aux_sym_6440 L) :
    aux_sym_2804 (mid x y).aux_sym_2728 ^ 2 ≤ (aux_sym_2804 x.aux_sym_2728 ^ 2 + aux_sym_2804 y.aux_sym_2728 ^ 2) / 2 - dist x.aux_sym_2728 y.aux_sym_2728 ^ 2 / 4 := by
  have h := dist_le_lem_113 x y (const ((x.aux_sym_181 + y.aux_sym_181) / 2))
  rw [dist_comm _ x, dist_comm _ y, dist_comm _ (mid x y), dist_eq_lem_107 hm, dist_eq_lem_107 hm,
    dist_eq_lem_107 hm, dist_eq_lem_100 hm x y] at h
  nlinarith [sq_nonneg ((mid x y).aux_sym_181 - (x.aux_sym_181 + y.aux_sym_181) / 2)]

end aux_sym_6440
end aux_sym_4249
