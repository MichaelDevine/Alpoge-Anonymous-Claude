import Proofs.Topology.ZmodPrimeFilter10

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_10020

namespace AuxNs5356

variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

theorem dist_nnreal_eq_lem_2 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * aux_sym_2804 x ^ 2 - aux_sym_2804 y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [dist_lem, aux_eq_lem_14871, aux_sym_1725, hc, aux_sym_6129]
  ring

theorem dist_nnreal_le_lem_22 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ aux_sym_2804 x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ aux_sym_2804 x - aux_sym_2804 y / 2 + e ^ 2 / c := by
  have h4 := dist_nnreal_eq_lem_2 x y
  have hr : aux_sym_2804 y ≤ aux_sym_2804 x + dist y x := by
    have := dist_triangle y x 0
    unfold aux_sym_2804
    linarith
  have aux_sym_6653 : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have aux_sym_2439 : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * aux_sym_2804 x - aux_sym_2804 y := by linarith
  have h_step_12493 : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ aux_sym_6653 hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (aux_sym_2804 x - aux_sym_2804 y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * aux_sym_2804 x - aux_sym_2804 y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA aux_sym_2439]
    nlinarith [sq_nonneg (aux_sym_2804 x - aux_sym_2804 y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end AuxNs5356

theorem aux_lem_26177 : AuxNs5356 := fun x y e c hd hc hx => by
  have := AuxNs5356.dist_nnreal_le_lem_22 x y e c hd hc hx
  linarith

end aux_sym_5167.E.AuxNs6720
