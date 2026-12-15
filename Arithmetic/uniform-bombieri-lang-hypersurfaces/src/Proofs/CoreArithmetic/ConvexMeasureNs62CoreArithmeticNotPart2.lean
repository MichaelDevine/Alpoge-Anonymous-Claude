module
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticLePart4
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoreArithmeticNot

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Real

theorem core_arithmetic_not_lem_12 {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (h_le_hyp_3772 : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (h_sum_eq_zero_hyp : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (h_step_hyp_59630 : P ≤ 2 / (p + 1) * h + 80) (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False :=
  core_arithmetic_not_lem hd hA hp hh (core_arithmetic_le_lem_4332 hd hA hp hh h_le_hyp_3772 hdisc h_sum_eq_zero_hyp h_step_hyp_59630) himage

end Corollaries.ConvexMeasureNs62
