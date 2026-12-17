module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.Order.NnrealFinsetNs3

def nnrealDef_56 (x y s t : ℝ≥0) : ℝ≥0 := min y t - max x s

theorem eq_of_nnreal_lem_218 (x y s t : ℝ≥0) : nnrealDef_56 x y s t = nnrealDef_56 s t x y := by
  simp only [nnrealDef_56, min_comm, max_comm]

theorem nnreal_eq_lem_72 {x y s t : ℝ≥0} (hst : s ≤ t) :
    (nnrealDef_56 x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [nnrealDef_56, NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_max]
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem eq_zero_of_nnreal_lem_24 {x y s t : ℝ≥0} (h : y ≤ s) : nnrealDef_56 x y s t = 0 := by
  unfold nnrealDef_56
  exact tsub_eq_zero_of_le ((min_le_left y t).trans (h.trans (le_max_right x s)))

theorem finset_sum_eq_of_nnreal_lem_2 {u v : ℕ → ℝ≥0} (hu : Antitone u) (aux_sym_6589 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : v N = 0) (j : ℕ) :
    ∑ j' ∈ Finset.range N, nnrealDef_56 (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j' _ => nnreal_eq_lem_72 (aux_sym_6589 (Nat.le_succ j')),
    Finset.sum_range_sub' (fun k => ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

theorem finset_sum_eq_of_nnreal_lem_9 {u v : ℕ → ℝ≥0} (hu : Antitone u) (aux_sym_6589 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : u N = 0) (j' : ℕ) :
    ∑ j ∈ Finset.range N, nnrealDef_56 (u (j + 1)) (u j) (v (j' + 1)) (v j') = v j' - v (j' + 1) := by
  simp only [eq_of_nnreal_lem_218 (u _)]
  exact finset_sum_eq_of_nnreal_lem_2 aux_sym_6589 hu h0.symm hN j'

end aux_sym_9833.Cone.Order.NnrealFinsetNs3
