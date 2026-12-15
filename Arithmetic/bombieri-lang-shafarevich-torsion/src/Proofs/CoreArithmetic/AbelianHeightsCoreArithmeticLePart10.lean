import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLePart13
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart40


noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix CoreArithmeticNs3868

theorem core_arithmetic_le_lem_6342 (g : ℕ) : 0 < coreArithmeticDef_764 g := by
  unfold coreArithmeticDef_764 matrixLinearDef_1024 matrixLinearDef_464
  exact lt_min (by positivity) (by norm_num)

theorem core_arithmetic_le_lem_1158 (g : ℕ) : coreArithmeticDef_764 g ≤ 1 / 2 :=
  min_le_right _ _

theorem core_arithmetic_prop_lem_732 (h : IsCoreArithmeticLePred288) :
    IsCoreArithmeticLePred136 :=
  fun g M hM => h g _ (core_arithmetic_le_lem_6342 g) M hM

theorem core_arithmetic_prop_lem_2938 (hS : IsMatrixExistsPred144)
    (hE : IsCoreArithmeticEqPred576) : IsCoreArithmeticLePred230 :=
  hE hS

theorem core_arithmetic_lt_lem_504 (hS : IsMatrixExistsPred144)
    (hE : IsCoreArithmeticEqPred576) :
    ∀ g : ℕ, 0 < 4 ∧ IsContMatrixAbsExistsPred g 2 4 :=
  fun g => ⟨by norm_num, hE hS g 2 le_rfl⟩

theorem core_arithmetic_prop_lem_2174 (hL : IsCoreArithmeticEqPred492)
    (hV : IsCoreArithmeticEqPred802) (hQ : IsCoreArithmeticEqPred1242)
    (hN : IsMatrixDetLtPred2) (hInj : IsMatrixExistsPred188)
    (hnz : IsMatrixNeZeroPred4) : IsCoreArithmeticEqPred1154 := by
  have val_fld_2546 := hL hInj hnz
  have hV4 := hV linear_recurrence_eq_lem_910 core_arithmetic_eq_lem_5840
    core_arithmetic_eq_lem_5802 matrix_linear_eq_lem_9216
    matrix_eq_lem_2482 matrix_linear_eq_lem_3270
  have h_le_hyp_14684 := hQ linear_recurrence_eq_lem_910 hV4
  intro g M hM log_height_le_lem_26 γ hγ hcong τ hτ A h hθ
  obtain ⟨hunit, rfl⟩ :=
    val_fld_2546 g M hM (dvd_trans (by norm_num : (6 : ℕ) ∣ 12) log_height_le_lem_26) γ hγ hcong τ hτ A h hθ
  have h0 := hN val_fld_2546 h_le_hyp_14684 g M hM log_height_le_lem_26 γ hγ hcong τ hτ _ h hθ
  rw [h0, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hunit.ne_zero]

theorem core_arithmetic_lt_lem_250 (hL : IsCoreArithmeticEqPred492)
    (hV : IsCoreArithmeticEqPred802) (hQ : IsCoreArithmeticEqPred1242)
    (hN : IsMatrixDetLtPred2) (hInj : IsMatrixExistsPred188)
    (hnz : IsMatrixNeZeroPred4) : ∀ g : ℕ, 0 < 12 ∧ IsMatrixDetLtPred4 g 12 :=
  fun g => ⟨by norm_num, core_arithmetic_prop_lem_2174 hL hV hQ hN hInj hnz g⟩

theorem core_arithmetic_prop_lem_3736 (h4 : IsCoreArithmeticLePred232) (hP : IsCoreArithmeticLePred122)
    (hD : IsCoreArithmeticLePred358) (hc : IsCoreArithmeticLePred204) (hχ : IsCoreArithmeticLePred446)
    (hF : IsCoreArithmeticLePred452) (IsConvexMeasureExistsPred82 : IsCoreArithmeticLePred482)
    (hX : IsCoreArithmeticLePred114) (matrix_eq_zero_lem_168 : IsCoreArithmeticLePred382)
    (hS : IsCoreArithmeticLePred10) (hb : IsCoreArithmeticLePred480) (hPL : IsCoreArithmeticLePred104) :
    IsCoreArithmeticLePred86 :=
  ⟨IsConvexMeasureExistsPred82 h4 hD hc, hX h4 hc hχ, matrix_eq_zero_lem_168 h4 hc hF, hS, hb,
    hPL h4 hP (IsConvexMeasureExistsPred82 h4 hD hc) (hX h4 hc hχ) (matrix_eq_zero_lem_168 h4 hc hF)⟩

end Arithmetic2.AbelianHeights

