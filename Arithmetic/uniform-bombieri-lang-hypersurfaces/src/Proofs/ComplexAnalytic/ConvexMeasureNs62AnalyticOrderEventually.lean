module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEqPart4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open UpperHalfPlane Filter

theorem analytic_order_eventually_lem {f : ℂ → ℂ} {τ : ℍ} (hf : AnalyticAt ℂ f τ)
    (h0 : discrMatrixDef τ ≠ 0) (h1728 : discrMatrixDef τ ≠ 1728) (e : ℕ) (he : (e : ℕ∞) ≤ analyticOrderAt f τ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H τ ∧
      (∀ᶠ z in nhds (τ : ℂ), f z = (discrMatrixDef (ofComplex z) - discrMatrixDef τ) ^ e * H z) ∧
      (analyticOrderAt f τ = e → H τ ≠ 0) := by
  set u : ℂ → ℂ := fun z => discrMatrixDef (ofComplex z) - discrMatrixDef τ with h_step_hyp_27284
  have hu1 : analyticOrderAt u τ = 1 := by
    simpa [h0, h1728] using discr_ne_zero_lem_10 τ
  have hua : AnalyticAt ℂ u τ := (analyticOrderAt_ne_zero.1 (by rw [hu1]; exact one_ne_zero)).1
  obtain ⟨v, hva, abs_sum_le_lem_246, hvu⟩ := (hua.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast hu1)
  by_cases htop : analyticOrderAt f τ = ⊤
  · refine ⟨0, analyticAt_const, ?_, fun h => absurd (htop.symm.trans h) (ENat.top_ne_natCast e)⟩
    filter_upwards [analyticOrderAt_eq_top.1 htop] with z hz
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    have polynomial_rings_eq_lem_5740 : e ≤ k := by exact_mod_cast (hk ▸ he)
    obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
    have hvc : ContinuousAt v τ := hva.continuousAt
    have h_ne_zero_hyp_1860 : ∀ᶠ z in nhds (τ : ℂ), v z ≠ 0 := hvc.eventually_ne abs_sum_le_lem_246
    refine ⟨fun z => (z - τ) ^ (k - e) * g z / v z ^ e, ?_, ?_, ?_⟩
    · exact (((analyticAt_id.sub analyticAt_const).pow _).mul hga).div (hva.pow e)
        (pow_ne_zero e abs_sum_le_lem_246)
    · filter_upwards [hfg, hvu, h_ne_zero_hyp_1860] with z hfz h_eq_hyp_7570 h_step_hyp_30824
      have h_step_hyp_51210 : discrMatrixDef (ofComplex z) - discrMatrixDef τ = (z - τ) * v z := by
        simpa [h_step_hyp_27284] using h_eq_hyp_7570
      rw [hfz, h_step_hyp_51210, smul_eq_mul, mul_pow]
      have hk' : k = e + (k - e) := (Nat.add_sub_cancel' polynomial_rings_eq_lem_5740).symm
      conv_lhs => rw [hk', pow_add]
      field_simp
    · intro hfe
      have h_step_hyp_60634 : k = e := by exact_mod_cast hk.trans hfe
      subst h_step_hyp_60634
      simp [hg0, abs_sum_le_lem_246]

end Corollaries.ConvexMeasureNs62
