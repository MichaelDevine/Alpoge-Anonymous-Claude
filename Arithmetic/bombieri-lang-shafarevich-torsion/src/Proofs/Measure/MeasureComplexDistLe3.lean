import Proofs.General.AuxLemmas649
import Proofs.MvPolynomial.MvpolyMatrixComplex43
import Proofs.Measure.MeasureMvpolyMatrixNeZero
import Proofs.Measure.MeasureMvpolyMatrix31
import Proofs.MvPolynomial.MvpolyMatrixDet108
import Proofs.MvPolynomial.MvpolyMatrixLinIndepEq
import Proofs.Measure.MeasureMvpolyMatrix2
import Proofs.Measure.MeasureIntegrableIntegral12
import Proofs.Measure.MeasureIntegrableIntegralEqZero6
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq5
import Proofs.Measure.MeasureIntegrableIntegralNeZero
import Proofs.Measure.MeasureComplexDerivLe6

noncomputable section

open MeasureTheory Metric Set

namespace aux_sym_5167.AuxNs5459.AuxNs376

open MvpolyMatrixNs41

variable {N : ℕ}

private theorem aux_le_lem_10644 (X : ℂ → AuxStruct22 N) : 0 ≤ aux_sym_1195 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (Finset.sum_nonneg fun _ _ => by positivity)

theorem aux_lem_21335 : auxDef_12747 := by
  intro hL hG h_step_28269 h_step_41740 h_step_40194 h_step_48615 hPL _ h_step_18872 N n C δ φ hφ
  obtain ⟨h, hc⟩ := h_step_18872 N n C δ φ hφ
  obtain ⟨β, h_step_10953, hβ⟩ := MeasureMvpolyNs21.complex_analytic_ne_zero_of_mvpoly_lem_2 h_step_28269 h_step_41740 h_step_48615 hc
  obtain ⟨A₀, hA₀⟩ := MvpolyMatrixNs45.le_of_mvpoly_lem_24 h_step_41740 C.toCone C.field h
  obtain ⟨A₁, hA₁⟩ := MeasureIntegrableNs11.integral_complex_ne_zero_of_mvpoly_lem hL C.field C.degrees.1 h h_step_10953
  refine ⟨max A₀ A₁, fun T => ?_⟩
  obtain ⟨T', hT'⟩ := MeasureIntegrableNs21.matrix_complex_le_of_mvpoly_lem_2 hL hG C.toPair h β T
  refine ⟨T', fun X c L hX hX1 => ?_⟩
  obtain ⟨han, hpd⟩ := MeasureMvpolyNs5.matrix_complex_mem_of_mvpoly_lem_4 h_step_41740 hc hX
  obtain ⟨U, h_step_37350, aux_sym_6395, h_step_54005⟩ := h_step_40194 n (mvpolyComplexDef_12 C.value h L X) han
    fun z hz => hpd z (sphere_subset_closedBall hz)
  obtain ⟨hbasis, h_step_36366⟩ := MvpolyMatrixNs30.complex_dist_le_of_mvpoly_lem_2 hPL hc hX hX1 aux_sym_6395 h_step_54005
  have hcmp := MeasureMvpolyNs7.matrix_complex_le_of_mvpoly_lem_3 hL hG h_step_28269 hβ hX hX1 hpd h_step_37350 aux_sym_6395 h_step_54005
  refine ⟨auxDef_4436 U c, hT' X c L U hX hX1 h_step_37350 h_step_54005 hcmp, hbasis, fun z hz => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h_step_36366 z hz
    refine ⟨h1, ?_, h2⟩
    rw [MvpolyMatrixNs58.sum_eq_of_mvpoly_matrix_lem hPL hX (sphere_subset_closedBall hz) (h_step_54005 z hz)]
    exact (hA₀ _ (hX.1 z (sphere_subset_closedBall hz)).1 (hX1 z hz)).trans (le_max_left _ _)
  · have h_step_22516 := MeasureComplexNs5.le_of_complex_dist_lem_5 hL hG h_step_28269 hX.2.1.1 (fun z hz => (hX.1 z hz).1.1) hX1
    refine (MeasureIntegrableNs37.integral_complex_le_of_mvpoly_lem hG h hX h_step_37350
      (fun z hz => MvpolyMatrixNs58.sum_le_of_mvpoly_matrix_lem hPL hX (ball_subset_closedBall hz)
        (hcmp z (ball_subset_closedBall hz)))
      (fun z hz => ?_)).trans ?_
    · rw [hX1 z hz, one_pow, one_mul,
        MvpolyMatrixNs58.sum_eq_of_mvpoly_matrix_lem hPL hX (sphere_subset_closedBall hz) (h_step_54005 z hz)]
    · refine (hA₁ X hX.2.1.1 fun z hz => ⟨(hX.1 z hz).1.1, h_step_22516 z hz⟩).trans ?_
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith [aux_le_lem_10644 X])

end aux_sym_5167.AuxNs5459.AuxNs376
