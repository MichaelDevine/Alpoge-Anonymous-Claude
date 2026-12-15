module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace CoreArithmeticNs3324

theorem supp_tot_deg_le_of_mvpoly_poly_lem_4 (hP : IsAbsLePred88) (f : ℤ[X]) (k X d : ℕ) (hd : 1 ≤ d) :
    |(ArithmeticFunction.moebius d : ℝ) * cardAbsDef_4 f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k)| ≤
      |(ArithmeticFunction.moebius d : ℝ)| * abelianHeightsDef_528 f (d ^ k) := by
  have h := hP f (d ^ k) X (Nat.one_le_pow _ _ hd)
  push_cast at h
  have e : (ArithmeticFunction.moebius d : ℝ) * cardAbsDef_4 f (d ^ k) X -
        X * ((ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k) =
      (ArithmeticFunction.moebius d : ℝ) * ((cardAbsDef_4 f (d ^ k) X : ℝ) - X * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k) := by
    ring
  rw [e, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

theorem abs_eq_lem_878 (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| = if Squarefree d then 1 else 0 := by
  split_ifs with h
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    simp
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    simp

end CoreArithmeticNs3324

open CoreArithmeticNs3324 in
theorem abs_sum_le_lem_154 (hP : IsAbsLePred88) : CoreArithmeticNs3324 := by
  intro f k Y X _
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * cardAbsDef_4 f (d ^ k) X -
          X * ((ArithmeticFunction.moebius d : ℝ) * abelianHeightsDef_528 f (d ^ k) / (d : ℝ) ^ k)|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ)| * abelianHeightsDef_528 f (d ^ k) :=
        Finset.sum_le_sum fun d hd => supp_tot_deg_le_of_mvpoly_poly_lem_4 hP f k X d (Finset.mem_Icc.mp hd).1
    _ = ∑ d ∈ Finset.Icc 1 Y with Squarefree d, (abelianHeightsDef_528 f (d ^ k) : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [abs_eq_lem_878]
        split_ifs <;> simp

end Arithmetic2.LinearRecurrenceNs154
