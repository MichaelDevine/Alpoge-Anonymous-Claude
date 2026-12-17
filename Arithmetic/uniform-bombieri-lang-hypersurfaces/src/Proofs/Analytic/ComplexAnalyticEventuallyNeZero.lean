module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
public import Proofs.Analytic.ComplexAnalyticDeriv7

@[expose] public section

namespace AuxNs3019.AuxNs273


open UpperHalfPlane Filter

theorem complex_analytic_ne_zero_lem_5 {f : ℂ → ℂ} {τ : ℍ} (hf : AnalyticAt ℂ f τ)
    (h0 : aux_sym_10519 τ ≠ 0) (h1728 : aux_sym_10519 τ ≠ 1728) (e : ℕ) (he : (e : ℕ∞) ≤ analyticOrderAt f τ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H τ ∧
      (∀ᶠ z in nhds (τ : ℂ), f z = (aux_sym_10519 (ofComplex z) - aux_sym_10519 τ) ^ e * H z) ∧
      (analyticOrderAt f τ = e → H τ ≠ 0) := by
  set u : ℂ → ℂ := fun z => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ with h_step_24134
  have hu1 : analyticOrderAt u τ = 1 := by
    simpa [h0, h1728] using aux_lem_11461 τ
  have hua : AnalyticAt ℂ u τ := (analyticOrderAt_ne_zero.1 (by rw [hu1]; exact one_ne_zero)).1
  obtain ⟨v, hva, aux_sym_10642, hvu⟩ := (hua.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast hu1)
  by_cases htop : analyticOrderAt f τ = ⊤
  · refine ⟨0, analyticAt_const, ?_, fun h => absurd (htop.symm.trans h) (ENat.top_ne_natCast e)⟩
    filter_upwards [analyticOrderAt_eq_top.1 htop] with z hz
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    have aux_sym_8524 : e ≤ k := by exact_mod_cast (hk ▸ he)
    obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
    have hvc : ContinuousAt v τ := hva.continuousAt
    have h_step_49562 : ∀ᶠ z in nhds (τ : ℂ), v z ≠ 0 := hvc.eventually_ne aux_sym_10642
    refine ⟨fun z => (z - τ) ^ (k - e) * g z / v z ^ e, ?_, ?_, ?_⟩
    · exact (((analyticAt_id.sub analyticAt_const).pow _).mul hga).div (hva.pow e)
        (pow_ne_zero e aux_sym_10642)
    · filter_upwards [hfg, hvu, h_step_49562] with z hfz h_step_43379 h_step_27208
      have h_step_45351 : aux_sym_10519 (ofComplex z) - aux_sym_10519 τ = (z - τ) * v z := by
        simpa [h_step_24134] using h_step_43379
      rw [hfz, h_step_45351, smul_eq_mul, mul_pow]
      have hk' : k = e + (k - e) := (Nat.add_sub_cancel' aux_sym_8524).symm
      conv_lhs => rw [hk', pow_add]
      field_simp
    · intro hfe
      have h_step_53676 : k = e := by exact_mod_cast hk.trans hfe
      subst h_step_53676
      simp [hg0, aux_sym_10642]

end AuxNs3019.AuxNs273
