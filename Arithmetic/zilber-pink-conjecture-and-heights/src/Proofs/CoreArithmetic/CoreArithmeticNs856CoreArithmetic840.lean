module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.Order.CoreArithmeticNs856

def coreArithmeticDef_840 (x y s t : ℝ≥0) : ℝ≥0 := min y t - max x s

theorem core_arithmetic_le_lem_2778 (x y s t : ℝ≥0) : coreArithmeticDef_840 x y s t = coreArithmeticDef_840 s t x y := by
  simp only [coreArithmeticDef_840, min_comm, max_comm]

theorem core_arithmetic_eq_lem_19926 {x y s t : ℝ≥0} (hst : s ≤ t) :
    (coreArithmeticDef_840 x y s t : ℝ) = ((min y t - x : ℝ≥0) : ℝ) - ((min y s - x : ℝ≥0) : ℝ) := by
  simp only [coreArithmeticDef_840, NNReal.coe_sub_def, NNReal.coe_min, NNReal.coe_max]
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  have hx := x.2
  have hs := s.2
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem sum_eq_zero_lem_128 {x y s t : ℝ≥0} (h : y ≤ s) : coreArithmeticDef_840 x y s t = 0 := by
  unfold coreArithmeticDef_840
  exact tsub_eq_zero_of_le ((min_le_left y t).trans (h.trans (le_max_right x s)))

theorem sum_mem_lem_138 {u v : ℕ → ℝ≥0} (hu : Antitone u) (core_arithmetic_eq_lem_15176 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : v N = 0) (j : ℕ) :
    ∑ j' ∈ Finset.range N, coreArithmeticDef_840 (u (j + 1)) (u j) (v (j' + 1)) (v j') = u j - u (j + 1) := by
  apply NNReal.coe_injective
  rw [NNReal.coe_sum, Finset.sum_congr rfl fun j' _ => core_arithmetic_eq_lem_19926 (core_arithmetic_eq_lem_15176 (Nat.le_succ j')),
    Finset.sum_range_sub' (fun k => ((min (u j) (v k) - u (j + 1) : ℝ≥0) : ℝ)) N, hN, ← h0,
    min_eq_left (hu (Nat.zero_le j))]
  simp

theorem sum_mem_lem_1986 {u v : ℕ → ℝ≥0} (hu : Antitone u) (core_arithmetic_eq_lem_15176 : Antitone v) (h0 : u 0 = v 0) {N : ℕ}
    (hN : u N = 0) (j' : ℕ) :
    ∑ j ∈ Finset.range N, coreArithmeticDef_840 (u (j + 1)) (u j) (v (j' + 1)) (v j') = v j' - v (j' + 1) := by
  simp only [core_arithmetic_le_lem_2778 (u _)]
  exact sum_mem_lem_138 core_arithmetic_eq_lem_15176 hu h0.symm hN j'

end AnalyticZeroFree.Cone.Order.CoreArithmeticNs856
