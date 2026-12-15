import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428ConstantZero
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.MatrixLinearNs1428

theorem core_arithmetic_eq_lem_14342 : constantZero := by
  intro κ _ y A t0 hy hA h_eventually_hyp_212 h0
  have hY : AnalyticAt ℂ y t0 := AnalyticAt.pi (f := fun k t => y t k) hy
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨n, g, hg, hg0, hfg⟩ := hY.exists_eventuallyEq_pow_smul_nonzero_iff.2 coeff_ne_zero_of_val_lem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · exact absurd (by simpa [h0] using hfg.self_of_nhds.symm) hg0
    · exact ⟨m, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, g t0 k ≠ 0 := by
    by_contra h
    push Not at h
    exact hg0 (funext h)
  have matrix_linear_mem_lem_2216 : ∀ l, AnalyticAt ℂ (fun t => g t l) t0 :=
    (analyticAt_pi_iff (f := fun l t => g t l)).1 hg
  set F : ℂ → ℂ := fun t => ∑ l, A t k l * g t l - deriv (fun s => g s k) t with hF
  have h_eq_hyp_322 : ∀ᶠ t in 𝓝[≠] t0, (m + 1 : ℂ) * g t k = (t - t0) * F t := by
    filter_upwards [nhdsWithin_le_nhds (h_eventually_hyp_212.and (hfg.eventually_nhds.and
      hg.eventually_analyticAt)), self_mem_nhdsWithin] with t ⟨hd, hyg, hgt⟩ ht
    have h_step_hyp_11710 : (t - t0) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.2 ht)
    have h_diff_hyp_32 : DifferentiableAt ℂ (fun s => g s k) t :=
      ((analyticAt_pi_iff (f := fun l s => g s l)).1 hgt k).differentiableAt
    have hloc : (fun s => y s k) =ᶠ[𝓝 t] fun s => (s - t0) ^ (m + 1) * g s k := by
      filter_upwards [hyg] with s hs
      simp [hs]
    have deriv_coeff_nat_deg_le_lem_6 : HasDerivAt (fun s => (s - t0) ^ (m + 1)) ((m + 1 : ℂ) * (t - t0) ^ m) t := by
      simpa using ((hasDerivAt_id t).sub_const t0).fun_pow (m + 1)
    have diff_deriv_eq_lem_12 : deriv (fun s => y s k) t =
        (m + 1 : ℂ) * (t - t0) ^ m * g t k + (t - t0) ^ (m + 1) * deriv (fun s => g s k) t := by
      rw [hloc.deriv_eq]
      exact (deriv_coeff_nat_deg_le_lem_6.mul h_diff_hyp_32.hasDerivAt).deriv
    have hsum : ∑ l, A t k l * y t l = (t - t0) ^ (m + 1) * ∑ l, A t k l * g t l := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have := congrFun hyg.self_of_nhds l
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]
      ring
    have heq := hd k
    rw [diff_deriv_eq_lem_12, hsum] at heq
    apply mul_left_cancel₀ h_step_hyp_11710
    simp only [hF]
    linear_combination heq
  have h_step_hyp_34548 : ∀ l, ContinuousAt (fun t => A t k l) t0 := fun l => (hA k l).continuousAt
  have h_cont_hyp_22 : ∀ l, ContinuousAt (fun t => g t l) t0 := fun l => (matrix_linear_mem_lem_2216 l).continuousAt
  have hdc : ContinuousAt (fun t => deriv (fun s => g s k) t) t0 := (matrix_linear_mem_lem_2216 k).deriv.continuousAt
  have hFc : ContinuousAt F t0 := by
    simp only [hF]
    fun_prop
  have e1 : Tendsto (fun t => (m + 1 : ℂ) * g t k) (𝓝[≠] t0) (𝓝 ((m + 1 : ℂ) * g t0 k)) :=
    ((h_cont_hyp_22 k).const_mul _).tendsto.mono_left nhdsWithin_le_nhds
  have e2 : Tendsto (fun t => (t - t0) * F t) (𝓝[≠] t0) (𝓝 ((t0 - t0) * F t0)) :=
    (((continuousAt_id.sub continuousAt_const).mul hFc).tendsto).mono_left nhdsWithin_le_nhds
  have hlim := tendsto_nhds_unique e1 (e2.congr' (h_eq_hyp_322.mono fun t ht => ht.symm))
  rw [sub_self, zero_mul] at hlim
  exact hk ((mul_eq_zero.1 hlim).resolve_left (Nat.cast_add_one_ne_zero m))

end MatrixLinearNs2372.MatrixLinearNs1428
