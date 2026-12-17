module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureIntegrableZmodLe
public import Proofs.Measure.MeasurableMeasureIntegrableLe58

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem of_log_nnreal_lem_19 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc) (h_step_463 : w.AuxNs3805 sc Q a)
    (h_step_53617 : w.AuxNs3805 sc Q b) (h_step_9391 : w.AuxNs3805 sc Q (a + b))
    (h_step_51697 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_step_27970 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + b))}
    (h_step_38144 : ZmodNnrealStruct h_step_27970)
    (h_step_1644 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • ((a + b) + a))) {h_step_41135 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • ((a + b) + a))}
    (h_step_5834 : ZmodNnrealStruct h_step_41135)
    (h_step_33368 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • ((a + b) + b))) {h_step_13993 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • ((a + b) + b))}
    (h_step_757 : ZmodNnrealStruct h_step_13993) {h_step_46274 : ZmodDistLogStruct2 w sc q a} {h_step_8617 : ZmodDistLogStruct2 w sc q b}
    {h_step_9565 : ZmodDistLogStruct2 w sc q (a + b)} (ha : ZmodNnrealStruct h_step_46274) (hb : ZmodNnrealStruct h_step_8617) (hab : ZmodNnrealStruct h_step_9565) :
    aux_sym_7087 (add h_step_46274.toAuxStruct302 h_step_8617.toAuxStruct302) h_step_9565.toAuxStruct302 (aux_decl_302 sc 2) := by
  unfold aux_sym_10207.AuxNs207.aux_sym_7087
  intro X hX
  show dist (h_step_46274.Y X ⊞₂ h_step_8617.Y X) (h_step_9565.Y X) ≤ aux_decl_302 sc 2
  have h_step_5649 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) h_step_5649
  have h_step_9525 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 h_step_463.aux_sym_3831.1 h_step_463.aux_sym_3831.1 h_step_463.le_one h_step_463.le_one h_step_463.supp
  have h_step_48967 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 h_step_463.aux_sym_3831.1 h_step_53617.aux_sym_3831.1 h_step_463.le_one h_step_53617.le_one h_step_463.supp
  have h_step_37852 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 h_step_53617.aux_sym_3831.1 h_step_463.aux_sym_3831.1 h_step_53617.le_one h_step_463.le_one h_step_53617.supp
  have h_step_24494 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 h_step_53617.aux_sym_3831.1 h_step_53617.aux_sym_3831.1 h_step_53617.le_one h_step_53617.le_one h_step_53617.supp
  have h_step_18918 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 h_step_9391.aux_sym_3831.1 h_step_463.aux_sym_3831.1 h_step_9391.le_one h_step_463.le_one h_step_9391.supp
  have aux_sym_7405 := MeasurableMeasureNs22.measure_integrable_of_measurable_lem_2 h_step_9391.aux_sym_3831.1 h_step_53617.aux_sym_3831.1 h_step_9391.le_one h_step_53617.le_one h_step_9391.supp
  have h_step_28466 : integralNnrealFinsetDef sc.n (a + b) a = integralNnrealFinsetDef sc.n a a + integralNnrealFinsetDef sc.n a b := by
    rw [MeasurableMeasureNs22.eq_of_nnreal_lem_241, MeasurableMeasureNs22.eq_of_integrable_nnreal_lem_2 _ _ _ _ h_step_9525 h_step_48967]
  have h_step_40264 : integralNnrealFinsetDef sc.n (a + b) b = integralNnrealFinsetDef sc.n a b + integralNnrealFinsetDef sc.n b b := by
    rw [MeasurableMeasureNs22.eq_of_nnreal_lem_241, MeasurableMeasureNs22.eq_of_integrable_nnreal_lem_2 _ _ _ _ h_step_37852 h_step_24494, MeasurableMeasureNs22.eq_of_nnreal_lem_241 sc.n b a]
  have aux_sym_6563 : integralNnrealFinsetDef sc.n (a + b) (a + b) =
      integralNnrealFinsetDef sc.n a a + 2 * integralNnrealFinsetDef sc.n a b + integralNnrealFinsetDef sc.n b b := by
    rw [MeasurableMeasureNs22.eq_of_integrable_nnreal_lem_2 _ _ _ _ h_step_18918 aux_sym_7405, h_step_28466, h_step_40264]
    ring
  have h1 := le_of_zmod_log_lem_10 hQ h_step_49029 hT h_step_463 h_step_53617 h_step_51697 h_step_38144 ha hb hX
  have h2 := le_of_zmod_log_lem_10 hQ h_step_49029 hT h_step_9391 h_step_463 h_step_1644 h_step_5834 hab ha hX
  have h3 := le_of_zmod_log_lem_10 hQ h_step_49029 hT h_step_9391 h_step_53617 h_step_33368 h_step_757 hab hb hX
  rw [h_step_28466] at h2
  rw [h_step_40264] at h3
  have n1 := ha.aux_sym_9005 X hX
  have aux_sym_6544 := hb.aux_sym_9005 X hX
  have aux_sym_1186 := hab.aux_sym_9005 X hX
  rw [aux_sym_6563] at aux_sym_1186
  have key := MeasurableMeasureNs22.dist_le_lem_116 (u := h_step_46274.Y X) (v := h_step_8617.Y X) (z := h_step_9565.Y X) (η := 1 / sc.T)
    (δ := aux_decl_302 sc 2 ^ 2 / 100) (A := integralNnrealFinsetDef sc.n a a) (B := integralNnrealFinsetDef sc.n b b) (C := integralNnrealFinsetDef sc.n a b)
    (by linarith [(abs_le.mp n1).2]) (by linarith [(abs_le.mp aux_sym_6544).2]) (by linarith [(abs_le.mp aux_sym_1186).2])
    (by linarith [(abs_le.mp h1).2]) (by linarith [(abs_le.mp h2).1]) (by linarith [(abs_le.mp h3).1])
  have aux_sym_8951 : (10 : ℝ) ^ 18 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have h_step_19614 : 0 < sc.T := by linarith [show (0 : ℝ) < 10 ^ 18 by positivity]
  have hu0 : 0 < sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_pos_of_pos h_step_19614 _
  have h_step_42112 : (sc.T ^ (-(1 / 9 : ℝ))) ^ 9 = 1 / sc.T := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h_step_19614.le]
    norm_num [Real.rpow_neg_one]
  have aux_sym_5187 : aux_decl_302 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by
    unfold aux_decl_302
    norm_num
  have hu1 : sc.T ^ (-(1 / 9 : ℝ)) ≤ 1 / 100 := by
    refine (pow_le_pow_iff_left₀ hu0.le (by norm_num) (by norm_num : (9 : ℕ) ≠ 0)).1 ?_
    rw [h_step_42112, div_le_iff₀ h_step_19614]
    nlinarith
  have hsq : dist (h_step_46274.Y X ⊞₂ h_step_8617.Y X) (h_step_9565.Y X) ^ 2 ≤ aux_decl_302 sc 2 ^ 2 := by
    refine key.trans ?_
    rw [← h_step_42112, aux_sym_5187]
    set u := sc.T ^ (-(1 / 9 : ℝ))
    have h7 : u ^ 7 ≤ 1 / 100 :=
      le_trans (pow_le_of_le_one hu0.le (by linarith) (by norm_num)) hu1
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    nlinarith [mul_le_mul_of_nonneg_left h7 hu2]
  exact (pow_le_pow_iff_left₀ dist_nonneg (by rw [aux_sym_5187]; positivity) two_ne_zero).1 hsq

end aux_sym_10207.aux_sym_7357
