import Mathlib
import Proofs.ZetaLSeries.DeductionPrimeSpectrumIdealPart3
import Proofs.ZetaLSeries.DeductionDiscrDiffAbs
import Proofs.ZetaLSeries.DeductionZetaLseriesNe
import Proofs.WittSubspace.DeductionWittSubspaceEqPart12
import Proofs.ZetaLSeries.AnalyticZeroFreeRightHalfZero

namespace Deduction

namespace SchemeSetting

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem witt_subspace_eq_lem_522 (hFE : DedekindZetaDiscrDiffStruct) (h : AnalyticZeroFree.AllNumberFieldsZeroFreeAboveHalf) : Statement2 := by
  intro K _ _
  obtain ⟨W, h_nat_deg_eq_hyp, h_step_hyp_38784, h_nonempty_hyp_16⟩ := h K
  have h_diff_on_diff_hyp_30 := diff_ne_zero_lem_8 hFE K
  have hA : ∀ w : ℂ, 1 / 2 < w.re → zetaLseriesDef hFE K w ≠ 0 := by
    intro w hw
    have h_zmod_eq_hyp_14 : zetaLseriesDef hFE K w = W w :=
      witt_subspace_eq_of_diff_on_diff_lem (σ := 1 / 2) h_diff_on_diff_hyp_30.differentiableOn h_nat_deg_eq_hyp
        (fun s hs => by rw [dedekind_zeta_eq_lem_6 hFE K hs, h_step_hyp_38784 s hs]) hw
    rw [h_zmod_eq_hyp_14]
    exact h_nonempty_hyp_16 w hw
  have hB : ∀ w : ℂ, 0 < w.re → (zetaLseriesDef hFE K w = 0 ↔ ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE K w = 0) := by
    intro w hw
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0, Complex.zero_re] at hw
      exact lt_irrefl _ hw
    rw [zeta_lseries_eq_lem_14 hFE K hw0, div_eq_zero_iff, ← zeta_lseries_iff_lem hFE K hw]
    exact ⟨fun h' => h'.resolve_right hw0, fun h' => Or.inl h'⟩
  refine ⟨zetaLseriesDef hFE K, h_diff_on_diff_hyp_30, fun s hs => dedekind_zeta_eq_lem_6 hFE K hs, ?_⟩
  intro s hs hz
  rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
  · exfalso
    have hxi : ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE K s = 0 := (hB s hs).1 hz
    have h_step_hyp_50174 : ZetaLSeriesNs2.mvpolyPolyMatrixDef_100 hFE K (1 - s) = 0 := by
      rw [ZetaLSeriesNs2.dedekind_zeta_discr_abs_lt_lem]
      exact hxi
    have core_arithmetic_eq_of_has_deriv_lem_2 : (1 - s).re = 1 - s.re := by simp [Complex.sub_re, Complex.one_re]
    have h1 : 1 / 2 < (1 - s).re := by rw [core_arithmetic_eq_of_has_deriv_lem_2]; linarith
    have h2 : 0 < (1 - s).re := by linarith
    exact hA (1 - s) h1 ((hB (1 - s) h2).2 h_step_hyp_50174)
  · exact heq
  · exact absurd hz (hA s hgt)

end SchemeSetting

end Deduction
