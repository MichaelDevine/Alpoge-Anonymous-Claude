module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140

open Complex Filter Topology

namespace ComplexAnalyticNs192

theorem analytic_order_ne_lem {h : ℂ → ℂ} (hh : Differentiable ℂ h) (w : ℂ) (hw : h w ≠ 0)
    (z : ℂ) : analyticOrderAt h z ≠ ⊤ := by
  intro htop
  have h0 : h =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hU : AnalyticOnNhd ℂ h Set.univ := fun x _ => hh.analyticAt x
  exact hw (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) h0 (Set.mem_univ w))

theorem complex_analytic_eq_lem_310 (t a b : ℂ) (ht : t ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    t * (((n : ℂ) * t ^ (n - 1) * 1 * a + t ^ n * b) / (t ^ n * a)) = n + t * (b / a) := by
  rcases n with _ | k
  · simp
  · simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

theorem analytic_order_tendsto_deriv_ne_lem_2 {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (coeff_ne_zero_of_val_lem : analyticOrderAt f z ≠ ⊤) :
    Tendsto (fun s => (s - z) * (deriv f s / f s)) (𝓝[≠] z)
      (𝓝 (analyticOrderNatAt f z : ℂ)) := by
  set n := analyticOrderNatAt f z
  obtain ⟨g, hg, h_ne_zero_hyp_186, hfg⟩ := hf.analyticOrderAt_ne_top.mp coeff_ne_zero_of_val_lem
  have hfg' : f =ᶠ[𝓝 z] fun s => (s - z) ^ n * g s := by simpa only [smul_eq_mul] using hfg
  have hd : deriv f =ᶠ[𝓝 z] deriv (fun s => (s - z) ^ n * g s) := hfg'.deriv
  have hg' : ∀ᶠ s in 𝓝 z, AnalyticAt ℂ g s := hg.eventually_analyticAt
  have hgne : ∀ᶠ s in 𝓝 z, g s ≠ 0 := hg.continuousAt.eventually_ne h_ne_zero_hyp_186
  have key : (fun s => (n : ℂ) + (s - z) * (deriv g s / g s)) =ᶠ[𝓝[≠] z]
      fun s => (s - z) * (deriv f s / f s) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hfg'.eventually_nhds,
      nhdsWithin_le_nhds hd, nhdsWithin_le_nhds hg', nhdsWithin_le_nhds hgne]
      with s hs h1 h2 h3 h4
    have log_height_finrank_log_le_lem_8 : s - z ≠ 0 := sub_ne_zero.mpr hs
    have hD : HasDerivAt (fun s => (s - z) ^ n * g s)
        ((n : ℂ) * (s - z) ^ (n - 1) * 1 * g s + (s - z) ^ n * deriv g s) s :=
      (((hasDerivAt_id s).sub_const z).pow n).mul h3.differentiableAt.hasDerivAt
    rw [h2, hD.deriv, h1.self_of_nhds]
    exact (complex_analytic_eq_lem_310 (s - z) (g s) (deriv g s) log_height_finrank_log_le_lem_8 h4 n).symm
  have hc : ContinuousAt (fun s => (n : ℂ) + (s - z) * (deriv g s / g s)) z :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.div hg.continuousAt h_ne_zero_hyp_186))
  have hlim := (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' key
  simpa using hlim

end ComplexAnalyticNs192

open ComplexAnalyticNs192

theorem analytic_order_sum_eq_of_diff_on_diff_lem {ι : Type} [Fintype ι] (F : ℂ → ℂ) (f : ι → ℂ → ℂ) (b : ι → ℂ)
    (R : ℂ → ℂ) (hF : Differentiable ℂ F) (hf : ∀ k, Differentiable ℂ (f k))
    (hR : DifferentiableOn ℂ R {s | 0 < s.re}) (val_fld_1424 : ∀ s : ℂ, 1 < s.re → F s ≠ 0)
    (hf1 : ∀ k, ∀ s : ℂ, 1 < s.re → f k s ≠ 0)
    (heq : ∀ s : ℂ, 1 < s.re → deriv F s / F s = ∑ k, b k * (deriv (f k) s / f k s) + R s)
    (z : ℂ) (hz : 0 < z.re) :
    (analyticOrderNatAt F z : ℂ) = ∑ k, b k * (analyticOrderNatAt (f k) z : ℂ) := by
  set U : Set ℂ := {s | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (1 : ℝ) < (2 : ℂ).re := by norm_num
  let G : ℂ → ℂ := fun s => deriv F s / F s - (∑ k, b k * (deriv (f k) s / f k s) + R s)
  have hM : ∀ h : ℂ → ℂ, Differentiable ℂ h → MeromorphicOn h U :=
    fun h hh x _ => (hh.analyticAt x).meromorphicAt
  have h_measurable_hyp_90 : MeromorphicOn G U := by
    have hsum : MeromorphicOn (fun s => ∑ k, b k * (deriv (f k) s / f k s)) U :=
      MeromorphicOn.fun_sum fun k _ =>
        (MeromorphicOn.const (b k)).mul (((hM _ (hf k)).deriv).div (hM _ (hf k)))
    have h_le_hyp_14146 : MeromorphicOn R U := fun x hx => (hR.analyticAt (hUo.mem_nhds hx)).meromorphicAt
    exact (((hM _ hF).deriv).div (hM _ hF)).sub (hsum.add h_le_hyp_14146)
  have val_fld_4718 : meromorphicOrderAt G 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds h2)] with s hs
    simp only [G, heq s hs, sub_self]
  have h_step_hyp_8710 : ∀ᶠ s in 𝓝[≠] z, G s = 0 := by
    rw [← meromorphicOrderAt_eq_top_iff]
    by_contra coeff_ne_zero_of_val_lem
    exact h_measurable_hyp_90.meromorphicOrderAt_ne_top_of_isPreconnected hUc hz (by simp [U]) coeff_ne_zero_of_val_lem val_fld_4718
  have hT : Tendsto (fun s => (s - z) * (deriv F s / F s) -
      (∑ k, b k * ((s - z) * (deriv (f k) s / f k s)) + (s - z) * R s)) (𝓝[≠] z)
      (𝓝 ((analyticOrderNatAt F z : ℂ) -
        (∑ k, b k * (analyticOrderNatAt (f k) z : ℂ) + (z - z) * R z))) := by
    refine (analytic_order_tendsto_deriv_ne_lem_2 (hF.analyticAt z)
      (analytic_order_ne_lem hF 2 (val_fld_1424 2 h2) z)).sub ((tendsto_finset_sum _ fun k _ => ?_).add ?_)
    · exact (analytic_order_tendsto_deriv_ne_lem_2 ((hf k).analyticAt z)
        (analytic_order_ne_lem (hf k) 2 (hf1 k 2 h2) z)).const_mul (b k)
    · have h_le_hyp_12520 : ContinuousAt R z := (hR.differentiableAt (hUo.mem_nhds hz)).continuousAt
      exact (((continuousAt_id.sub continuousAt_const).mul h_le_hyp_12520).tendsto).mono_left
        nhdsWithin_le_nhds
  have val_fld_2864 : Tendsto (fun s => (s - z) * (deriv F s / F s) -
      (∑ k, b k * ((s - z) * (deriv (f k) s / f k s)) + (s - z) * R s)) (𝓝[≠] z) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h_step_hyp_8710] with s hs
    have hs' : (s - z) * G s = 0 := by rw [hs, mul_zero]
    rw [← hs']
    simp only [G]
    rw [mul_sub, mul_add, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  have hlim := tendsto_nhds_unique hT val_fld_2864
  rw [sub_self, zero_mul, add_zero] at hlim
  linear_combination hlim

end ArtinDedekindLSeries.WittSubspaceNs1140
