import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMvpolyMatrix20
import Proofs.Measure.MeasureMvpolyMatrix6
import Proofs.Measure.MeasureComplexDerivLe6
import Proofs.Measure.MeasureMvpolyMatrixEq9
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq5
import Proofs.Measure.MeasureMvpolyMatrix28
import Proofs.Measure.MeasureIntegrableIntegral47
import Proofs.Measure.MeasureIntegrableIntegralNeZero
import Proofs.Measure.MeasureIntegrableIntegral17

noncomputable section

open MeasureTheory Metric Set

namespace aux_sym_5167.AuxNs5459

open MeasureMvpolyNs26 MvpolyComplexNs5 MeasureMvpolyNs3 MvpolyMatrixNs45 MeasureMvpolyNs27 MeasureIntegrableNs14 MeasureIntegrableNs11
  AuxNs1796 MeasureMvpolyNs18 MeasureMvpolyNs17 MeasureComplexNs5

private theorem aux_le_lem_10644 {N : ℕ} (X : ℂ → AuxStruct22 N) : 0 ≤ aux_sym_1195 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem aux_lem_4299 : auxDef_2735 := by
  intro hL hG h_step_28269 h_step_41740 _ h_step_40194 h_step_18872 h_step_48615 N n C δ φ hφ
  obtain ⟨R, e, σ, c, hc⟩ := h_step_18872 N n C δ φ hφ
  obtain ⟨β, h_step_10953, hβ⟩ := complex_analytic_ne_zero_of_mvpoly_lem_2 h_step_28269 h_step_41740 h_step_48615 hc
  obtain ⟨A₀, hA₀⟩ := le_of_mvpoly_lem_24 h_step_41740 C.toCone σ c
  obtain ⟨A₁, hA₁⟩ := integral_complex_ne_zero_of_mvpoly_lem hL σ hc.1 c h_step_10953
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := matrix_complex_le_of_mvpoly_lem (C := C.toCone) hL hG σ c β T
  refine ⟨T', fun X B L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := matrix_complex_mem_of_mvpoly_lem_2 hc hX hX1
  obtain ⟨U, h_step_37350, aux_sym_6395, h_step_54005⟩ := h_step_40194 n (mvpolyComplexDef_12 σ c L X) han hpd
  obtain ⟨hframe, h_step_36366⟩ := matrix_det_ne_zero_of_mvpoly_lem_2 h_step_41740 hc hX hX1 h_step_37350 aux_sym_6395 h_step_54005
  have hσ := mvpoly_eval_mem_of_complex_lem h_step_41740 hc
  have hcmp := matrix_complex_le_of_mvpoly_lem_3 (C := C.toCone) hL hG h_step_28269 hβ hX hX1
    (fun z hz => matrix_of_mvpoly_complex_lem_2 h_step_41740 hc hX hz) h_step_37350 aux_sym_6395 h_step_54005
  refine ⟨aux_sym_5633 U B, hT' X B L U hX hX1 h_step_37350 h_step_54005 hcmp, hframe, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_step_36366 z hz
    refine ⟨h1, ?_, h2⟩
    rw [sum_eq_of_mvpoly_matrix_lem c hσ h_step_41740 hX.1 (sphere_subset_closedBall hz) (h_step_54005 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1.1 (hX1 z hz)).trans (le_max_left _ _)
  · have h_step_22516 := le_of_complex_dist_lem_5 hL hG h_step_28269 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1.1) hX1
    refine (integral_complex_le_of_mvpoly_lem hG c hX h_step_37350
      (fun z hz => sum_le_of_mvpoly_matrix_lem c hσ h_step_41740 hX.1 (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        sum_eq_of_mvpoly_matrix_lem c hσ h_step_41740 hX.1 (sphere_subset_closedBall hz) (h_step_54005 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1.1, h_step_22516 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [aux_le_lem_10644 X])

end aux_sym_5167.AuxNs5459
