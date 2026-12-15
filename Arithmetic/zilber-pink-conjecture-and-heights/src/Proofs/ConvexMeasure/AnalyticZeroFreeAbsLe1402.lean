module

public import Proofs.ConvexMeasure.AnalyticZeroFreePrimeSum8Part2

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology Set

theorem abs_le_lem_1402 {y t : ℝ} (hy0 : 0 ≤ y) (polynomial_rings_le_lem_1006 : y ≤ rexp t) (ht : 0 ≤ t) :
    |integralDef_44 y| ≤ 4 + t := by
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [convex_measure_eq_lem_1306 hy0 hy1, abs_le]
    have h2 : 0 ≤ y ^ 2 := sq_nonneg y
    have h3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h32 : y ^ 3 ≤ y ^ 2 := by nlinarith
    have h_eq_hyp_9418 : y ^ 4 ≤ y ^ 3 := by nlinarith
    have h21 : y ^ 2 ≤ y := by nlinarith
    constructor <;> nlinarith
  · rw [log_eq_lem_68 hy1.le]
    have h_ne_zero_hyp_608 : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    have hlt : Real.log y ≤ t := by
      rw [← Real.log_exp t]
      exact Real.log_le_log (by linarith) polynomial_rings_le_lem_1006
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem prime_sum_mem_of_supp_lem {a : ℕ → ℝ} (hfin : (Function.support a).Finite)
    (G : ℕ → ℝ) :
    ∑' p : Nat.Primes, a p * G p = ∑ n ∈ hfin.toFinset, if n.Prime then a n * G n else 0 := by
  rw [prime_prop_of_sum_lem_8 fun n => a n * G n]
  refine tsum_eq_sum fun n hn => ?_
  have h : a n = 0 := by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hn
  simp [h]

end AnalyticZeroFree
