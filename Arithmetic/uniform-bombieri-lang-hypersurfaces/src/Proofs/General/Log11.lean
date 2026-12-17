module
public import Proofs.General.LogLe19
public import Proofs.General.Log9

@[expose] public section

namespace AuxNs3019.AuxNs273

open Real

theorem aux_lem_13984 {p A d h P R D : ℝ} (hd : 1 ≤ d) (hA : 10 ^ 30 * d ^ 7 ≤ A)
    (hp : A ^ 600 < p) (hh : 0 ≤ h) (h_step_13691 : h + 1 ≤ 3600 * (1 + A * (1 + D)) * log p)
    (hdisc : D ≤ d * R + d ^ 2 * log d)
    (h_step_5122 : R ≤ log (6 * p) + d * P + 2 * d ^ 2 * log p +
      10 ^ 33 * d ^ 6 * (h + log p ^ 3) / p ^ (1 / 4 : ℝ))
    (h_step_52772 : P ≤ 2 / (p + 1) * h + 80) (himage : p ≤ 10 ^ 700 * (d + h) ^ 120) : False :=
  of_log_lem_2 hd hA hp hh (log_le_lem_558 hd hA hp hh h_step_13691 hdisc h_step_5122 h_step_52772) himage

end AuxNs3019.AuxNs273
