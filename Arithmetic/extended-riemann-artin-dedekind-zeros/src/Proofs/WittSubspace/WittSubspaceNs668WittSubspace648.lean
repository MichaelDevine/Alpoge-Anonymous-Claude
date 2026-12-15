import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois
import Proofs.ZetaLSeries.WittSubspaceNs668ZetaLseries

namespace Deduction.WittSubspaceNs668

open NumberField NumberField.InfinitePlace Complex

noncomputable section

theorem witt_subspace_prop_lem_648 (h_eq_hyp_6606 : Statement2) {K : Type} [Field K] [NumberField K]
    {c : ZetaLSeriesNs6 K} {M : Type} [Field M] [NumberField M] (h : IsZetaLseriesPropPred c M) : c.IsAbelianHeightsEqPred152 := by
  obtain ⟨f, E, g, hf, hE, hg, hfeq, h_nat_deg_ne_zero_hyp_8, coreArithmeticDef_2274⟩ := h
  obtain ⟨Z, h_diff_on_diff_hyp_30, h_step_hyp_1654, h_mem_hyp_3606⟩ := h_eq_hyp_6606 M
  refine ⟨f, hf, hfeq, ?_⟩
  intro s hs matrix_eq_lem_1888
  have hF : Differentiable ℂ (fun t => f t * g t - E t * Z t) :=
    (hf.mul hg).sub (hE.mul h_diff_on_diff_hyp_30)
  have hFa : AnalyticOnNhd ℂ (fun t => f t * g t - E t * Z t) Set.univ :=
    fun z _ => hF.analyticAt z
  have hopen : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {t : ℂ | 1 < t.re} := by norm_num
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun t => f t * g t - E t * Z t) =ᶠ[nhds (2 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h2] with t ht
    have ht' : 1 < t.re := ht
    simp only [Pi.zero_apply]
    rw [h_step_hyp_1654 t ht', coreArithmeticDef_2274 t ht', sub_self]
  have witt_subspace_eq_zero_lem_174 := hFa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) matrix_linear_eq_of_mvpoly_poly_lem_12 (Set.mem_univ s)
  simp only [Pi.zero_apply, matrix_eq_lem_1888, zero_mul, zero_sub, neg_eq_zero] at witt_subspace_eq_zero_lem_174
  have h_le_hyp_12500 : Z s = 0 := (mul_eq_zero.mp witt_subspace_eq_zero_lem_174).resolve_left (h_nat_deg_ne_zero_hyp_8 s hs)
  exact h_mem_hyp_3606 s hs h_le_hyp_12500

end

end Deduction.WittSubspaceNs668
