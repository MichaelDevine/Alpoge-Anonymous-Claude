module
public import Proofs.Measure.MeasureExpLogDefs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1923

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem aux_le_lem_4255 {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {M t : ℝ} (hM₁ : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (ht : sc.T ≤ t) :
    2 / t + 2 * aux_sym_9833.aux_sym_406 (M * sc.T ^ (-10 : ℝ)) (sc.T ^ (1 / 2000 : ℝ)) ≤ 2 * aux_sym_7357.aux_decl_302 sc 8 := by
  set T := sc.T with h_step_53689
  have h_step_49552 : (100 : ℝ) ≤ T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_26114 : M ≤ T ^ (1 : ℝ) :=
    hM.trans (Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num))
  have h_step_31128 : 0 ≤ M * T ^ (-10 : ℝ) := mul_nonneg aux_sym_7333 (Real.rpow_nonneg aux_sym_4786.le _)
  have hτ : M * T ^ (-10 : ℝ) ≤ T ^ (-9 : ℝ) := by
    calc M * T ^ (-10 : ℝ) ≤ T ^ (1 : ℝ) * T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_26114 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ (-9 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
  have aux_sym_4030 : (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ T ^ (-6 : ℝ) := by
    calc (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4) ≤ (T ^ (-9 : ℝ)) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = T ^ (-27 / 4 : ℝ) := by rw [← Real.rpow_mul aux_sym_4786.le]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hh : T ^ (1 / 2000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_37908 : M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-6 : ℝ) := by
    calc M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ) ≤ T ^ (-9 : ℝ) * T ^ (1 : ℝ) :=
          mul_le_mul hτ hh (Real.rpow_nonneg aux_sym_4786.le _) (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ (-8 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
      _ ≤ T ^ (-6 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hsq : (2 * T ^ (-3 : ℝ)) ^ 2 = 4 * T ^ (-6 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-3 : ℝ)), ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hk : aux_sym_9833.aux_sym_406 (M * T ^ (-10 : ℝ)) (T ^ (1 / 2000 : ℝ)) ≤ 2 * T ^ (-3 : ℝ) := by
    unfold aux_sym_9833.aux_sym_406
    calc Real.sqrt (3 * (M * T ^ (-10 : ℝ)) ^ ((3 : ℝ) / 4)
          + M * T ^ (-10 : ℝ) * T ^ (1 / 2000 : ℝ))
        ≤ Real.sqrt ((2 * T ^ (-3 : ℝ)) ^ 2) := by
          apply Real.sqrt_le_sqrt; rw [hsq]; linarith
      _ = 2 * T ^ (-3 : ℝ) := Real.sqrt_sq (by positivity)
  have h3 : T ^ (-3 : ℝ) ≤ T ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hinv : T ^ (-1 : ℝ) = 1 / T := by rw [Real.rpow_neg_one, one_div]
  have htT : 2 / t ≤ 2 / T := div_le_div_of_nonneg_left (by norm_num) aux_sym_4786 ht
  have hs : (3 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; rw [Real.le_sqrt (by norm_num) aux_sym_4786.le]; linarith
  have hfin : 3 * T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := by
    calc 3 * T ^ (-1 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg aux_sym_4786.le _)
      _ = T ^ (-1 / 2 : ℝ) := by rw [← Real.rpow_add aux_sym_4786]; norm_num
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 8)) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 8 = T ^ (-((1 / 3 : ℝ) ^ 8)) := rfl
  rw [h_step_1806]
  have : 2 / T = 2 * T ^ (-1 : ℝ) := by rw [hinv]; ring
  nlinarith [hk, h3, htT, hfin, this]

end aux_sym_10207.AuxNs200.AuxNs1923
