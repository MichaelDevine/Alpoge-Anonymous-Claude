module
public import Proofs.LinearRecurrence.ExplicitInequalitiesSeparableCoeffNatPart2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open Polynomial

namespace CombinatoricsGraphNs188

private theorem abs_le_lem_1934 {c x H : ℝ} {i d : ℕ} (hc : |c| ≤ H) (hx : 1 ≤ |x|)
    (hi : i ≤ d) : |c * x ^ i| ≤ H * |x| ^ d := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul hc (pow_le_pow_right₀ hx hi) (by positivity) ((abs_nonneg c).trans hc)

end CombinatoricsGraphNs188

theorem abs_le_lem_1856 : CombinatoricsGraphNs188 := by
  intro f H hH m hm
  have hx : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  rw [eval_eq_sum_range, Int.cast_sum]
  calc |∑ i ∈ Finset.range (f.natDegree + 1), ((f.coeff i * m ^ i : ℤ) : ℝ)|
      ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |((f.coeff i * m ^ i : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), (H : ℝ) * |(m : ℝ)| ^ f.natDegree := by
        refine Finset.sum_le_sum fun i hi => ?_
        push_cast
        refine CombinatoricsGraphNs188.abs_le_lem_1934 ?_ hx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        exact_mod_cast hH i
    _ = ((f.natDegree + 1) * H : ℕ) * |(m : ℝ)| ^ f.natDegree := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
