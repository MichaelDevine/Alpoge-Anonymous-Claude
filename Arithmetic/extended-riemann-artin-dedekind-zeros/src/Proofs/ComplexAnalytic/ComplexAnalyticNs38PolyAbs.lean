module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

namespace ArtinDedekindLSeries.ComplexAnalyticNs38

open Filter Topology

namespace ComplexAnalyticNs100

def polyAbsDef (c : ℂ) (h : ℂ → ℂ) : Set ℂ := {z | ‖z - c‖ ≤ 7 / 4 ∧ h z = 0}

theorem complex_analytic_finite_of_diff_lem {h : ℂ → ℂ} {c : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    (polyAbsDef c h).Finite := by
  have hK : IsCompact (Metric.closedBall c (7 / 4)) := isCompact_closedBall c _
  have hU : AnalyticOnNhd ℂ h (Metric.closedBall c (7 / 4)) := fun z _ => hh.analyticAt z
  have hconn : IsConnected (Metric.closedBall c (7 / 4 : ℝ)) :=
    (convex_closedBall c _).isConnected (Metric.nonempty_closedBall.mpr (by norm_num))
  have hs := hU.preimage_zero_mem_codiscreteWithin hc
    (Metric.mem_closedBall_self (by norm_num)) hconn
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hs).subset ?_
  rintro z ⟨hz, h_step_hyp_21172⟩
  refine ⟨?_, by simp [h_step_hyp_21172]⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hz

theorem analytic_order_ne_lem {h : ℂ → ℂ} (hh : Differentiable ℂ h) (w : ℂ) (hw : h w ≠ 0)
    (z : ℂ) : analyticOrderAt h z ≠ ⊤ := by
  intro htop
  have h0 : h =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hU : AnalyticOnNhd ℂ h Set.univ := fun x _ => hh.analyticAt x
  exact hw (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) h0 (Set.mem_univ w))

theorem diff_iff_lem {h : ℂ → ℂ} {c ρ : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g ρ ≠ 0 ∧
      (∀ z, z ≠ ρ → (g z = 0 ↔ h z = 0)) ∧ ∀ z, h z = (z - ρ) ^ m * g z := by
  set m := analyticOrderNatAt h ρ
  obtain ⟨g₀, hg₀, h_step_hyp_53138, hfg⟩ :=
    (hh.analyticAt ρ).analyticOrderAt_ne_top.mp (analytic_order_ne_lem hh c hc ρ)
  classical
  let g : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else h z / (z - ρ) ^ m
  have h_ne_hyp_26 : ∀ z, z ≠ ρ → g z = h z / (z - ρ) ^ m := fun z hz => by simp [g, hz]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ z, z ≠ ρ → (z - ρ) ^ m ≠ 0 := fun z hz => pow_ne_zero _ (sub_ne_zero.mpr hz)
  refine ⟨m, g, fun z => ?_, by simp [g, h_step_hyp_53138], fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : z = ρ
    · subst hz
      have heq : g =ᶠ[𝓝 z] g₀ := by
        filter_upwards [hfg] with w hw
        by_cases hwz : w = z
        · subst hwz
          simp [g]
        · rw [h_ne_hyp_26 w hwz, hw, smul_eq_mul, mul_div_cancel_left₀ _ (deriv_coeff_nat_deg_le_lem_6 w hwz)]
      exact hg₀.differentiableAt.congr_of_eventuallyEq heq
    · have heq : g =ᶠ[𝓝 z] fun w => h w / (w - ρ) ^ m := by
        filter_upwards [eventually_ne_nhds hz] with w hw
        exact h_ne_hyp_26 w hw
      exact ((hh z).div ((differentiableAt_id.sub_const ρ).pow m)
        (deriv_coeff_nat_deg_le_lem_6 z hz)).congr_of_eventuallyEq heq
  · rw [h_ne_hyp_26 z hz, div_eq_zero_iff]
    exact ⟨fun h' => h'.resolve_right (deriv_coeff_nat_deg_le_lem_6 z hz), Or.inl⟩
  · by_cases hz : z = ρ
    · subst hz
      have h0 := hfg.self_of_nhds
      simp only [smul_eq_mul] at h0
      rw [h0, show g z = g₀ z by simp [g]]
    · rw [h_ne_hyp_26 z hz, mul_div_cancel₀ _ (deriv_coeff_nat_deg_le_lem_6 z hz)]

theorem diff_ncard_norm_exists_lem (k : ℕ) : ∀ (h : ℂ → ℂ) (c : ℂ), Differentiable ℂ h → h c ≠ 0 →
    (polyAbsDef c h).ncard = k →
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, h z = (∏ i, (z - ρ i)) * g z := by
  induction k with
  | zero =>
    intro h c hh hc hk
    have hempty : polyAbsDef c h = ∅ :=
      (Set.ncard_eq_zero (complex_analytic_finite_of_diff_lem hh hc)).mp hk
    refine ⟨0, Fin.elim0, h, fun i => i.elim0, hh, fun z hz h0 => ?_, fun z => by simp⟩
    have hmem : z ∈ polyAbsDef c h := ⟨hz, h0⟩
    rw [hempty] at hmem
    exact hmem
  | succ k ih =>
    intro h c hh hc hk
    have hfin := complex_analytic_finite_of_diff_lem hh hc
    obtain ⟨ρ, hρ⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hk]; exact Nat.succ_ne_zero k)
    have h_mem_hyp_3336 : ρ ≠ c := fun h_mem_hyp_3336 => hc (h_mem_hyp_3336 ▸ hρ.2)
    obtain ⟨m, g, hg, h_le_hyp_3138, h_ne_zero_hyp_186, h_eq_hyp_9086⟩ := diff_iff_lem (ρ := ρ) hh hc
    have matrix_linear_mem_lem_2216 : g c ≠ 0 := fun h0 => hc ((h_ne_zero_hyp_186 c h_mem_hyp_3336.symm).mp h0)
    have h_closed_hyp_32 : polyAbsDef c g = polyAbsDef c h \ {ρ} := by
      ext z
      by_cases hz : z = ρ
      · subst hz
        simp [polyAbsDef, h_le_hyp_3138]
      · simp [polyAbsDef, hz, h_ne_zero_hyp_186 z hz]
    have h_lt_hyp_224 : (polyAbsDef c g).ncard = k := by
      have := hfin.to_subtype
      rw [h_closed_hyp_32, Set.ncard_diff_singleton_of_mem hρ, hk]
      rfl
    obtain ⟨n, mvpoly_poly_fld_6, g', h_le_hyp_10892, hg', h_step_hyp_59168, hgg'⟩ := ih g c hg matrix_linear_mem_lem_2216 h_lt_hyp_224
    refine ⟨m + n, Fin.append (fun _ : Fin m => ρ) mvpoly_poly_fld_6, g', ?_, hg', h_step_hyp_59168, fun z => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa [Fin.append_left] using hρ.1
      · simpa [Fin.append_right] using h_le_hyp_10892 i
    · rw [h_eq_hyp_9086 z, hgg' z, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring

end ComplexAnalyticNs100

theorem factor_zeros_in_closed_ball (f : ℂ → ℂ) (c : ℂ) (hf : Differentiable ℂ f) (hc : f c ≠ 0) :
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, f z = (∏ i, (z - ρ i)) * g z :=
  ComplexAnalyticNs100.diff_ncard_norm_exists_lem _ f c hf hc rfl

end ArtinDedekindLSeries.ComplexAnalyticNs38
