module

public import Proofs.NumberField.NumberFieldMvpolyFinrank92
import Proofs.NumberField.NumberFieldFinrankAlgHomEq4

public section

namespace AuxNs3019.AuxNs4487

open aux_sym_4157 AuxNs3019.AuxNs2440

private lemma aux_eq_lem_10378 {K : Type} [Field K] {a b c z : K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (aux_sym_1439 : z ≠ c) :
    z = c + (c - b) / (aux_sym_243 a b c z * ((a - b) / (a - c)) - 1) := by
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h_step_51276 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h_step_44413 : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have h_step_21401 : z - c ≠ 0 := sub_ne_zero.mpr aux_sym_1439
  have hw : aux_sym_243 a b c z * ((a - b) / (a - c)) - 1 = (c - b) / (z - c) := by
    unfold aux_sym_243
    field_simp
    ring
  rw [hw, div_div_cancel₀ h_step_44413]
  ring

theorem aux_lem_16280 : auxDef_2321 := by
  intro K _ _ a b c z hab hac hbc aux_sym_1439
  set w := aux_sym_243 a b c z
  set v := w * ((a - b) / (a - c))
  have aux_sym_6589 := aux_sym_8418 w ((a - b) / (a - c))
  have hd := aux_le_lem_9477 (a - b) (a - c)
  have hv1 : ht (v - 1) ≤ ht v + Real.log 2 := by
    simpa [aux_sym_7452] using log_le_lem_657 v 1
  have hq : ht ((c - b) / (v - 1)) ≤ ht (c - b) + ht (v - 1) := aux_le_lem_9477 _ _
  have hz : ht z ≤ ht c + ht ((c - b) / (v - 1)) + Real.log 2 := by
    rw [aux_eq_lem_10378 hab hac hbc aux_sym_1439]
    exact aux_le_lem_992 _ _
  have hab' := log_le_lem_657 a b
  have h_step_51276 := log_le_lem_657 a c
  have h_step_44413 := log_le_lem_657 c b
  have ha := aux_sym_6339 a
  have hb := aux_sym_6339 b
  have hc := aux_sym_6339 c
  have aux_sym_5417 := Real.log_two_lt_d9
  linarith

end AuxNs3019.AuxNs4487
