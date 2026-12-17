import Proofs.General.AuxLemmas118
import Proofs.Measure.MeasureFilterContinuousEq3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

theorem aux_lem_30250 : auxDef_2192 := by
  intro X _ _ _ y z r e hr hd aux_sym_6612 he
  have aux_sym_9805 : aux_sym_2804 y ≤ e + r := (dist_triangle y z 0).trans (add_le_add hd hr.le)
  have q0 : 0 ≤ e ^ 2 / r := by positivity
  have sq := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_lem, hr] at sq
  refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 ?_
  rw [dist_lem, aux_eq_lem_14871, aux_sym_1725, hr, NNReal.coe_inv, NNReal.coe_ofNat]
  have cross : r / 4 * (e ^ 2 / r) ≤ (r - aux_sym_2804 y / 2) * (e ^ 2 / r) := mul_le_mul_of_nonneg_right (by linarith) q0
  rw [show r / 4 * (e ^ 2 / r) = e ^ 2 / 4 by field_simp] at cross
  nlinarith [sq_nonneg (r - aux_sym_2804 y), sq_nonneg (e ^ 2 / r)]

end aux_sym_5167.aux_sym_10058.AuxNs4887
