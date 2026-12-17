module

public import Proofs.Measure.MeasureIntegrableIntegralEq49

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology Set

theorem aux_le_lem_6142 {y t : ℝ} (hy0 : 0 ≤ y) (aux_sym_5826 : y ≤ rexp t) (ht : 0 ≤ t) :
    |integralDef_11 y| ≤ 4 + t := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [aux_eq_lem_2892 hy0 hy1, abs_le]
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h32 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have h_step_53731 : y ^ 4 ≤ y ^ 3 := by nlinarith
    have h21 : y ^ 2 ≤ y := by nlinarith
    constructor <;> nlinarith
  · rw [log_eq_lem_36 hy1.le]
    have h_step_17229 : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    have hlt : Real.log y ≤ t := by
      rw [← Real.log_exp t]
      exact Real.log_le_log (by linarith) aux_sym_5826
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem prime_sum_eq_lem_3 {a : ℕ → ℝ} (hfin : (Function.support a).Finite)
    (G : ℕ → ℝ) :
    ∑' p : Nat.Primes, a p * G p = ∑ n ∈ hfin.toFinset, if n.Prime then a n * G n else 0 := by
  rw [prime_sum_eq_lem_2 fun n => a n * G n]
  refine tsum_eq_sum fun n hn => ?_
  have h : a n = 0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hn
  simp [h]

end aux_sym_9833
