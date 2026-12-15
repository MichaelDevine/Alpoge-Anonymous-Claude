module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem complex_analytic_eq_lem_200 {D w : ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hw : AnalyticAt ℂ w 0)
    (h0 : ∀ k ≤ 4, iteratedDeriv k D 0 = 0)
    (hE : ∀ᶠ z in 𝓝 0, z ^ 2 * iteratedDeriv 2 D z - 12 * D z = z ^ 2 * w z * D z) :
    D =ᶠ[𝓝 0] 0 := by
  by_contra coeff_ne_zero_of_val_lem
  have h5 : ((5 : ℕ) : ℕ∞) ≤ analyticOrderAt D 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hD).2 fun i hi => h0 i (by omega)
  obtain ⟨m, g, hg, hg0, h_eq_hyp_986⟩ := hD.exists_eventuallyEq_pow_smul_nonzero_iff.2 coeff_ne_zero_of_val_lem
  have hm : analyticOrderAt D 0 = m := hD.analyticOrderAt_eq_natCast.2 ⟨g, hg, hg0, h_eq_hyp_986⟩
  have val_fld_5106 : 5 ≤ m := by rw [hm] at h5; exact_mod_cast h5
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp only [sub_zero, smul_eq_mul] at h_eq_hyp_986
  set G : ℂ → ℂ := fun z => z ^ (n + 2) * g z with h_step_hyp_17858
  set H₁ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * z ^ (n + 1) * g z + z ^ (n + 2) * deriv g z
    with h_step_hyp_55612
  set H₂ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * ((n : ℂ) + 1) * z ^ n * g z
    + 2 * ((n : ℂ) + 2) * z ^ (n + 1) * deriv g z + z ^ (n + 2) * deriv (deriv g) z with h_step_hyp_24894
  have h_le_hyp_8456 : D =ᶠ[𝓝 0] G := h_eq_hyp_986
  have hG₁ : deriv G =ᶠ[𝓝 0] H₁ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (hasDerivAt_pow (n + 2) z).mul hz.differentiableAt.hasDerivAt
    rw [show deriv G z = _ from this.deriv]
    simp only [h_step_hyp_55612, show n + 2 - 1 = n + 1 by omega]
    push_cast
    ring
  have hH₁ : deriv H₁ =ᶠ[𝓝 0] H₂ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (((hasDerivAt_pow (n + 1) z).const_mul ((n : ℂ) + 2)).mul
      hz.differentiableAt.hasDerivAt).add
      ((hasDerivAt_pow (n + 2) z).mul hz.deriv.differentiableAt.hasDerivAt)
    rw [show deriv H₁ z = _ from this.deriv]
    simp only [h_step_hyp_24894, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    push_cast
    ring
  have h2 : iteratedDeriv 2 D =ᶠ[𝓝 0] H₂ := by
    refine (h_le_hyp_8456.iteratedDeriv 2).trans ?_
    have e : iteratedDeriv 2 G = deriv (deriv G) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e]
    exact hG₁.deriv.trans hH₁
  set L : ℂ → ℂ := fun z => (((n : ℂ) + 2) * ((n : ℂ) + 1) - 12) * g z
    + 2 * ((n : ℂ) + 2) * z * deriv g z + z ^ 2 * deriv (deriv g) z - z ^ 2 * w z * g z
    with h_log_abs_hyp_20
  have hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hE.and (h_le_hyp_8456.and h2)), self_mem_nhdsWithin]
      with z ⟨hz, h_step_hyp_24340, hz2⟩ h_step_hyp_21172
    have h_log_hyp_186 : z ≠ 0 := h_step_hyp_21172
    rw [h_step_hyp_24340, hz2] at hz
    have key : z ^ (n + 2) * L z = 0 := by
      simp only [h_log_abs_hyp_20, h_step_hyp_24894, h_step_hyp_17858] at hz ⊢
      linear_combination hz
    exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ h_log_hyp_186)
  have hLc : ContinuousAt L 0 := by
    have c1 := hg.continuousAt
    have c2 := hg.deriv.continuousAt
    have matrix_linear_eq_lem_12938 := hg.deriv.deriv.continuousAt
    have combinatoricsGraphDef_634 := hw.continuousAt
    simp only [h_log_abs_hyp_20]
    fun_prop
  have := NormedField.nhdsNE_neBot (0 : ℂ)
  have h_le_hyp_4022 : L 0 = 0 :=
    tendsto_nhds_unique (hLc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hL.mono fun z hz => hz.symm))
  have hc : ((n : ℂ) + 2) * ((n : ℂ) + 1) - 12 ≠ 0 := by
    have hn : 3 ≤ n := by omega
    have : ((n + 2) * (n + 1) : ℕ) ≠ 12 := by nlinarith
    intro h
    apply this
    exact_mod_cast sub_eq_zero.1 h
  simp only [h_log_abs_hyp_20, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero] at h_le_hyp_4022
  exact hg0 ((mul_eq_zero.1 h_le_hyp_4022).resolve_left hc)

end Corollaries
