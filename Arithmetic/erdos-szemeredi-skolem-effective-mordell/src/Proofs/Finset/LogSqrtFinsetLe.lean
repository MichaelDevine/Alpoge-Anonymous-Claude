module
public import Proofs.NumberField.NumberFieldPolyFinrank12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

private theorem log_sqrt_le_lem_20 {u : ℝ} (hu : 0 ≤ u) : Real.log (u + 1) ≤ Real.sqrt u := by
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have aux_sym_4200 := Real.sum_le_exp_of_nonneg hs0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at aux_sym_4200
  rw [Real.log_le_iff_le_exp (by linarith)]
  nlinarith [mul_nonneg hs0 (sq_nonneg (Real.sqrt u - 3 / 2))]

theorem aux_lem_16484 : logDef_141 := by
  intro u a b hu hb h
  have hs0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu
  have h2 : u ≤ a + b * Real.sqrt u := by
    linarith [mul_le_mul_of_nonneg_left (log_sqrt_le_lem_20 hu) hb]
  nlinarith [sq_nonneg (b - Real.sqrt u)]

end aux_sym_5167.AuxNs191.AuxNs380
