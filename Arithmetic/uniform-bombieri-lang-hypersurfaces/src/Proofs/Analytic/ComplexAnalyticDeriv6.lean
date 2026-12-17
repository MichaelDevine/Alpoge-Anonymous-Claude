module
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.Periodic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Function.Periodic Filter Topology
open scoped Manifold Nat

theorem complex_ennreal_of_dist_lem {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) :
    HasFPowerSeriesOnBall (fun z => ∑' n, a n * z ^ n) (FormalMultilinearSeries.ofScalars ℂ a) 0
      (ENNReal.ofReal r) := by
  set P := FormalMultilinearSeries.ofScalars ℂ a
  have h_step_3470 : ENNReal.ofReal r ≤ P.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    have hsr : (s : ℝ) < r := by
      have := (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).mp hs
      simpa using this
    refine P.le_radius_of_summable_norm ?_
    have hz : ((s : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      simpa [Complex.norm_real, abs_of_nonneg s.coe_nonneg] using hsr
    have h1 := (summable_norm_iff.mpr (h _ hz))
    refine h1.congr fun n => ?_
    simp [P, norm_pow, Complex.norm_real, abs_of_nonneg s.coe_nonneg]
  have hpos : 0 < P.radius := lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hr) h_step_3470
  have h0 := (P.hasFPowerSeriesOnBall hpos).mono (ENNReal.ofReal_pos.mpr hr) h_step_3470
  have hsum : P.sum = fun z => ∑' n, a n * z ^ n := by
    funext z
    simp [P, FormalMultilinearSeries.sum, smul_eq_mul, mul_comm]
  rwa [hsum] at h0

theorem deriv_sum_eq_of_complex_lem {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) (n : ℕ) :
    iteratedDeriv n (fun z => ∑' k, a k * z ^ k) 0 = n ! * a n := by
  have hP := complex_ennreal_of_dist_lem hr h
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hP.factorial_smul 1 n]
  simp [nsmul_eq_mul]

theorem complex_analytic_of_dist_lem {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, a n * z ^ n) 0 :=
  (complex_ennreal_of_dist_lem hr h).analyticAt

theorem complex_lem_38 (a : ℕ → ℂ) : Summable fun n => a n * (0 : ℂ) ^ n :=
  (hasSum_single 0 fun n hn => by simp [zero_pow hn]).summable

theorem eq_of_complex_dist_lem_5 {b c : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hb : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => b n * z ^ n) (f z))
    (hc : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => c n * z ^ n) (f z)) : b = c := by
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → HasSum (fun n => (b - c) n * z ^ n) 0 := by
    intro z hz h0
    simpa [sub_mul] using (hb z hz h0).sub (hc z hz h0)
  have hs : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => (b - c) n * z ^ n := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0]
      exact complex_lem_38 _
    · exact (hd z hz h0).summable
  have hcont := (complex_analytic_of_dist_lem hr hs).continuousAt
  have aux_sym_8036 : (fun z => ∑' n, (b - c) n * z ^ n) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with z hz h0
    exact (hd z hz h0).tsum_eq
  have h_step_44196 : ∑' n, (b - c) n * (0 : ℂ) ^ n = 0 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' aux_sym_8036.symm)
  have aux_sym_398 : (fun z => ∑' n, (b - c) n * z ^ n) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    by_cases h0 : z = 0
    · rw [h0, h_step_44196]
    · exact (hd z hz h0).tsum_eq
  funext n
  have h1 := deriv_sum_eq_of_complex_lem hr hs n
  rw [aux_sym_398.iteratedDeriv_eq, iteratedDeriv_const] at h1
  split_ifs at h1 with hn
  · subst hn
    simpa [sub_eq_zero] using h1.symm
  · have h2 : (n ! : ℂ) * (b - c) n = 0 := h1.symm
    have h3 := (mul_eq_zero.mp h2).resolve_left (by exact_mod_cast n.factorial_ne_zero)
    simpa [sub_eq_zero] using h3

theorem of_complex_lem_408 {h : ℝ} (hh : 0 < h) {G : ℍ → ℂ} (hG : MDiff G)
    (hper : ∀ τ : ℍ, G (h +ᵥ τ) = G τ) {a : ℕ → ℂ} {Y : ℝ}
    (hY : ∀ τ : ℍ, Y < τ.im → HasSum (fun n => a n * qParam h τ ^ n) (G τ)) (τ : ℍ) :
    HasSum (fun n => a n * qParam h τ ^ n) (G τ) := by
  set f : ℂ → ℂ := G ∘ ofComplex with h_step_21895
  have hf : Function.Periodic f h := periodic_comp_ofComplex hper
  set Y' := max Y 0
  set r := Real.exp (-2 * Real.pi * Y' / h) with h_step_19755
  have hr : 0 < r := Real.exp_pos _
  have aux_sym_2202 : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 →
      ∃ τ' : ℍ, Y < τ'.im ∧ (τ' : ℂ) = invQParam h z ∧ qParam h τ' = z := by
    intro z hz h0
    have hz' : ‖z‖ < r := by simpa using hz
    have aux_sym_6739 : Y' < (invQParam h z).im := by
      rw [im_invQParam, h_step_19755] at *
      have aux_sym_5417 : Real.log ‖z‖ < -2 * Real.pi * Y' / h := by
        rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h0)]
        exact hz'
      have hpi := Real.pi_pos
      rw [lt_div_iff₀ hh] at aux_sym_5417
      have : -h / (2 * Real.pi) * Real.log ‖z‖ = -(h * Real.log ‖z‖) / (2 * Real.pi) := by ring
      rw [this, lt_div_iff₀ (by positivity)]
      nlinarith
    have hpos : 0 < (invQParam h z).im := lt_of_le_of_lt (le_max_right _ _) aux_sym_6739
    exact ⟨⟨_, hpos⟩, lt_of_le_of_lt (le_max_left _ _) aux_sym_6739, rfl, qParam_right_inv hh.ne' h0⟩
  have hS : ∀ z ∈ Metric.ball (0 : ℂ) r, Summable fun n => a n * z ^ n := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0]
      exact complex_lem_38 _
    · obtain ⟨τ', hτ', -, hq⟩ := aux_sym_2202 z hz h0
      simpa [hq] using (hY τ' hτ').summable
  set S : ℂ → ℂ := fun z => ∑' n, a n * z ^ n
  have h_step_42722 : AnalyticAt ℂ S 0 := complex_analytic_of_dist_lem hr hS
  have aux_sym_8036 : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → cuspFunction h f z = S z := by
    intro z hz h0
    obtain ⟨τ', hτ', hinv, hq⟩ := aux_sym_2202 z hz h0
    rw [cuspFunction_eq_of_nonzero _ _ h0, h_step_21895, Function.comp_apply, ← hinv, ofComplex_apply]
    simpa [S, hq] using (hY τ' hτ').tsum_eq.symm
  have h_step_33668 : cuspFunction h f =ᶠ[𝓝[≠] 0] S := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr), self_mem_nhdsWithin]
      with z hz h0
    exact aux_sym_8036 z hz h0
  have h0 : cuspFunction h f 0 = S 0 := by
    rw [cuspFunction_zero_eq_limUnder_nhds_ne]
    exact ((h_step_42722.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h_step_33668.symm).limUnder_eq
  have aux_sym_398 : cuspFunction h f =ᶠ[𝓝 0] S := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    by_cases h_step_18726 : z = 0
    · rw [h_step_18726, h0]
    · exact aux_sym_8036 z hz h_step_18726
  have hdiff : DifferentiableOn ℂ (cuspFunction h f) (Metric.ball 0 1) := by
    intro q hq
    by_cases aux_sym_2439 : q = 0
    · rw [aux_sym_2439]
      exact (h_step_42722.differentiableAt.congr_of_eventuallyEq aux_sym_398).differentiableWithinAt
    · have aux_sym_1386 : ‖q‖ < 1 := by simpa using hq
      have aux_sym_6739 := Function.Periodic.im_invQParam_pos_of_norm_lt_one hh aux_sym_1386 aux_sym_2439
      have hfd : DifferentiableAt   ℂ f (invQParam h q) :=
        (mdifferentiable_iff.mp     hG _ aux_sym_6739).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds aux_sym_6739)
      have := differentiableAt_cuspFunction hh.ne' hf hfd
      rw [qParam_right_inv hh.ne'   aux_sym_2439] at this
      exact this.differentiableWithinAt
  have hmem : qParam h τ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using norm_qParam_lt_one hh τ.im_pos
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hmem
  rw [eq_cuspFunction hh.ne' hf, h_step_21895, Function.comp_apply, ofComplex_apply] at hT
  refine hT.congr_fun fun n => ?_
  rw [aux_sym_398.iteratedDeriv_eq, deriv_sum_eq_of_complex_lem hr hS, sub_zero, smul_eq_mul, smul_eq_mul]
  have : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

end AuxNs3019
