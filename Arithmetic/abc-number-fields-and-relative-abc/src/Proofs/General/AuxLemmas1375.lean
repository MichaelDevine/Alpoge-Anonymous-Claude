import Proofs.General.AuxLemmas296
import Proofs.Measure.MeasureFilterDistEqZero2
import Proofs.Measure.MeasureIntegrableIntegral25
import Proofs.Measure.MeasureIntegralMatrix9

namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs5945
open aux_sym_4249 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_10020

theorem aux_lem_15561 : auxDef_2215 := by
  intro _ _ h_step_26455 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' h_step_53271 h_step_25656 hF hcard
  have h2 := (h_step_26455 S Z a b y y' e e' p m m' m'' hy hy' h_step_53271 h_step_25656 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have h_step_12747 : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have h_step_15434 : 0 ≤ S.aux_sym_5341 := by
    have hD : 0 ≤ S.aux_sym_9049 := (d.aux_sym_3481 h_step_53271.1).trans h_step_53271.2.2
    unfold AuxNs1460.aux_sym_5341
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.fld_2681.le
  have h_step_50446 := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have h_step_35396 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have aux_sym_8200 : |y.aux_sym_181 * y'.aux_sym_181| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul h_step_50446 h_step_35396 (abs_nonneg _) ((abs_nonneg _).trans h_step_50446)
  rw [aux_sym_6440.aux_eq_lem_6867 (show aux_sym_4249.aux_sym_127 (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp aux_sym_8200
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.AuxNs5945
