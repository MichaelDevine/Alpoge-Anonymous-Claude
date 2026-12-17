import Mathlib
import Proofs.Matrix.MatrixDetSubmodule37

set_option autoImplicit false

namespace aux_sym_6671.aux_sym_6529

open Complex Metric Filter Topology Set

section h_step_26615
variable {e : ℕ}

theorem convex_complex_mem_lem_2 {B : Set (Fin e → ℂ)} (hB : Convex ℝ B) (y w : Fin e → ℂ) :
    Convex ℝ {t : ℂ | y + t • w ∈ B} := by
  intro t₁ h₁ t₂ h₂ a b ha hb hab
  have h := hB h₁ h₂ ha hb hab
  have h2 : y + (a • t₁ + b • t₂) • w = a • (y + t₁ • w) + b • (y + t₂ • w) := by
    calc y + (a • t₁ + b • t₂) • w = (a + b) • y + (a • (t₁ • w) + b • (t₂ • w)) := by
          rw [hab, one_smul, add_smul, smul_assoc, smul_assoc]
      _ = a • (y + t₁ • w) + b • (y + t₂ • w) := by rw [smul_add, smul_add, add_smul]; abel
  show y + (a • t₁ + b • t₂) • w ∈ B
  rw [h2]; exact h

theorem eq_zero_of_convex_complex_lem {g : (Fin e → ℂ) → ℂ} {B : Set (Fin e → ℂ)} (h_step_1106 : IsOpen B) (hBc : Convex ℝ B)
    (hg : DifferentiableOn ℂ g B) {y z : Fin e → ℂ} (hy : y ∈ B) (hz : z ∈ B)
    (h0 : ∀ᶠ u in 𝓝 y, g u = 0) : g z = 0 := by
  have hcont : Continuous fun t : ℂ => y + t • (z - y) := continuous_const.add (continuous_id.smul continuous_const)
  have h_step_43265 : IsOpen {t : ℂ | y + t • (z - y) ∈ B} := h_step_1106.preimage hcont
  have h_step_3241 : IsPreconnected {t : ℂ | y + t • (z - y) ∈ B} := (convex_complex_mem_lem_2 hBc y (z - y)).isPreconnected
  have hφ : DifferentiableOn ℂ (fun t : ℂ => g (y + t • (z - y))) {t : ℂ | y + t • (z - y) ∈ B} :=
    hg.comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn (fun t ht => ht)
  have h_step_56053 : (0 : ℂ) ∈ {t : ℂ | y + t • (z - y) ∈ B} := by simp [hy]
  have h_step_17611 : (1 : ℂ) ∈ {t : ℂ | y + t • (z - y) ∈ B} := by simp [hz]
  have aux_sym_398 : (fun t : ℂ => g (y + t • (z - y))) =ᶠ[𝓝 0] 0 := by
    have ht : Tendsto (fun t : ℂ => y + t • (z - y)) (𝓝 0) (𝓝 y) := by
      have := hcont.tendsto 0
      simpa using this
    exact ht.eventually h0
  have := (hφ.analyticOnNhd h_step_43265).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_3241 h_step_56053 aux_sym_398 h_step_17611
  simpa using this

theorem frequently_nhds_ne_zero_of_complex_lem_2 {Ω : Set (Fin e → ℂ)} {g : (Fin e → ℂ) → ℂ} (h_step_54887 : IsOpen Ω) (h_step_12014 : IsPreconnected Ω)
    (hg : DifferentiableOn ℂ g Ω) (aux_sym_8036 : ∃ x ∈ Ω, g x ≠ 0) : ∀ x ∈ Ω, ∃ᶠ y in 𝓝 x, g y ≠ 0 := by
  intro x₁ hx₁
  by_contra hcon
  rw [not_frequently] at hcon
  simp only [ne_eq, not_not] at hcon
  have h_step_42651 : IsOpen {x : Fin e → ℂ | ∀ᶠ y in 𝓝 x, g y = 0} := isOpen_setOfPred_eventually_nhds
  have hsub : Ω ⊆ {x : Fin e → ℂ | ∀ᶠ y in 𝓝 x, g y = 0} := by
    refine h_step_12014.subset_of_closure_inter_subset h_step_42651 ⟨x₁, hx₁, hcon⟩ ?_
    rintro x ⟨hxc, h_step_30220⟩
    obtain ⟨r, hr, h_step_20552⟩ := Metric.isOpen_iff.1 h_step_54887 x h_step_30220
    obtain ⟨y, hyA, hyx⟩ := Metric.mem_closure_iff.1 hxc r hr
    have aux_sym_3246 : ∀ z ∈ ball x r, g z = 0 := fun z hz =>
      eq_zero_of_convex_complex_lem isOpen_ball (convex_ball x r) (hg.mono h_step_20552) (by rw [mem_ball, dist_comm]; exact hyx) hz hyA
    exact Filter.eventually_of_mem (ball_mem_nhds x hr) aux_sym_3246
  obtain ⟨x₀, hx₀, h_step_31226⟩ := aux_sym_8036
  exact h_step_31226 (hsub hx₀).self_of_nhds

theorem complex_eq_of_deriv_eventually_lem {φ ψ : ℂ → ℂ} {R ρ : ℝ} (hρ : 0 < ρ) (h_step_49983 : ρ < R) (hφ : DifferentiableOn ℂ φ (ball 0 R))
    (hψ : DifferentiableOn ℂ ψ (ball 0 R)) (h_step_43690 : ψ 0 ≠ 0) (h_step_46513 : ∀ t ∈ sphere (0:ℂ) ρ, ψ t ≠ 0)
    (hb : ∀ t ∈ ball (0:ℂ) R, ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖φ s‖ ≤ C * ‖ψ s‖) :
    ((2 * (Real.pi : ℂ) * I))⁻¹ • (∮ t in C(0, ρ), t⁻¹ • (φ t / ψ t)) = φ 0 / ψ 0 := by
  classical
  have h_step_12408 : 0 < R := hρ.trans h_step_49983
  have han : AnalyticOnNhd ℂ ψ (ball 0 R) := hψ.analyticOnNhd isOpen_ball
  have hiso : ∀ t ∈ ball (0:ℂ) R, ∀ᶠ s in 𝓝[≠] t, ψ s ≠ 0 := fun t ht => by
    rcases (han t ht).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0:ℂ) R).isPreconnected ht h
        (mem_ball_self h_step_12408)
      exact h_step_43690 (by simpa using this)
    · exact h
  obtain ⟨H, hH⟩ : ∃ H : ℂ → ℂ, ∀ t, H t = if ψ t = 0 then limUnder (𝓝[≠] t) (fun s => φ s / ψ s)
      else φ t / ψ t := ⟨_, fun t => rfl⟩
  have h_step_46829 : DifferentiableOn ℂ H (ball 0 R) := by
    intro t ht
    have hto : ball (0:ℂ) R ∈ 𝓝 t := isOpen_ball.mem_nhds ht
    by_cases h_step_1804 : ψ t = 0
    · obtain ⟨C, hC⟩ := hb t ht
      have aux_sym_398 : ∀ᶠ s in 𝓝 t, (s ≠ t → ψ s ≠ 0) ∧ ‖φ s‖ ≤ C * ‖ψ s‖ ∧ s ∈ ball (0:ℂ) R :=
        ((eventually_nhdsWithin_iff.1 (hiso t ht)).and (hC.and hto)).mono fun s hs => ⟨hs.1, hs.2.1, hs.2.2⟩
      obtain ⟨ε, hε, h_step_18803⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_398
      have hdiff : DifferentiableOn ℂ (fun s => φ s / ψ s) (ball t ε \ {t}) := fun s hs => by
        have h1 := h_step_18803 s hs.1
        have hst : s ≠ t := hs.2
        have h_step_2664 : ball (0:ℂ) R ∈ 𝓝 s := isOpen_ball.mem_nhds h1.2.2
        exact ((hφ.differentiableAt h_step_2664).div (hψ.differentiableAt h_step_2664) (h1.1 hst)).differentiableWithinAt
      have hbdd : BddAbove (norm ∘ (fun s => φ s / ψ s) '' (ball t ε \ {t})) := by
        refine ⟨C, ?_⟩
        rintro _ ⟨s, hs, rfl⟩
        have h1 := h_step_18803 s hs.1
        simp only [Function.comp, norm_div]
        exact (div_le_iff₀ (norm_pos_iff.2 (h1.1 hs.2))).2 h1.2.1
      have aux_sym_10764 := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds t hε) hdiff hbdd
      have heq : H =ᶠ[𝓝 t] Function.update (fun s => φ s / ψ s) t (limUnder (𝓝[≠] t) (fun s => φ s / ψ s)) := by
        filter_upwards [ball_mem_nhds t hε] with s hs
        by_cases hst : s = t
        · subst hst; rw [hH, if_pos h_step_1804, Function.update_self]
        · have h1 := h_step_18803 s hs
          rw [hH, if_neg (h1.1 hst), Function.update_of_ne hst]
      exact ((aux_sym_10764.differentiableAt (ball_mem_nhds t hε)).congr_of_eventuallyEq heq).differentiableWithinAt
    · have aux_sym_8036 : ∀ᶠ s in 𝓝 t, ψ s ≠ 0 := (hψ.continuousOn.continuousAt hto).eventually_ne h_step_1804
      have heq : H =ᶠ[𝓝 t] fun s => φ s / ψ s := aux_sym_8036.mono fun s hs => by rw [hH, if_neg hs]
      exact (((hφ.differentiableAt hto).div (hψ.differentiableAt hto) h_step_1804).congr_of_eventuallyEq
        heq).differentiableWithinAt
  have aux_sym_446 : DifferentiableOn ℂ H (closedBall 0 ρ) := h_step_46829.mono (closedBall_subset_ball h_step_49983)
  have hc := aux_sym_446.circleIntegral_sub_inv_smul (mem_ball_self hρ)
  have h_step_54194 : (∮ t in C(0, ρ), t⁻¹ • (φ t / ψ t)) = ∮ z in C(0, ρ), (z - 0)⁻¹ • H z := by
    refine circleIntegral.integral_congr hρ.le fun z hz => ?_
    simp only [sub_zero]
    rw [hH, if_neg (h_step_46513 z hz)]
  rw [h_step_54194, hc, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul, hH, if_neg h_step_43690]

theorem complex_deriv_le_of_dist_lem_7 {K : (Fin e → ℂ) → ℂ} {y : Fin e → ℂ} {r M : ℝ} (hr : 0 < r)
    (hK : DifferentiableOn ℂ K (ball y r)) (hM : ∀ z ∈ ball y r, ‖K z‖ ≤ M) :
    ‖fderiv ℂ K y‖ ≤ M / (r / 2) := by
  have aux_sym_7333 : 0 ≤ M := (norm_nonneg _).trans (hM y (mem_ball_self hr))
  have h_step_13652 : DifferentiableAt ℂ K y := hK.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have key : ∀ v : Fin e → ℂ, ‖v‖ ≤ 1 → ‖fderiv ℂ K y v‖ ≤ M / (r / 2) := by
    intro v aux_sym_6589
    have h_step_39849 : ∀ t : ℂ, ‖t‖ < r → y + t • v ∈ ball y r := fun t ht => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖t‖ * ‖v‖ ≤ ‖t‖ * 1 := by gcongr
        _ < r := by rw [mul_one]; exact ht
    have h_step_32322 : DifferentiableOn ℂ (fun t : ℂ => K (y + t • v)) (ball 0 r) := by
      refine hK.comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn ?_
      intro t ht
      exact h_step_39849 t (by simpa using ht)
    have hderiv : deriv (fun t : ℂ => K (y + t • v)) 0 = fderiv ℂ K y v := by
      have h1 : HasDerivAt (fun t : ℂ => y + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0:ℂ)).smul_const v).const_add y
      have h2 : HasFDerivAt K (fderiv ℂ K y) (y + (0:ℂ) • v) := by simpa using h_step_13652.hasFDerivAt
      exact (h2.comp_hasDerivAt (0:ℂ) h1).deriv
    have aux_sym_4352 : (0:ℝ) < r / 2 := by positivity
    have aux_sym_446 : closure (ball (0:ℂ) (r / 2)) ⊆ ball 0 r := by
      rw [closure_ball (0:ℂ) aux_sym_4352.ne']
      exact closedBall_subset_ball (by linarith)
    have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := r / 2) aux_sym_4352
      (h_step_32322.mono aux_sym_446).diffContOnCl (fun z hz => hM _ (h_step_39849 z (by rw [mem_sphere_zero_iff_norm.1 hz]; linarith)))
    rw [← hderiv]; exact hest
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rcases eq_or_ne v 0 with rfl | aux_sym_6589
  · simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 aux_sym_6589
    have aux_sym_10106 : ‖((‖v‖ : ℂ))⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
    have h4 := key _ aux_sym_10106.le
    rw [map_smul, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, norm_norm] at h4
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 aux_sym_6589)] at h4
    linarith [h4]

end h_step_26615

section h_step_14761
variable {e : ℕ}

theorem complex_deriv_ne_zero_of_eventually_lem {Ω : Set (Fin e → ℂ)} {f g : (Fin e → ℂ) → ℂ} (h_step_54887 : IsOpen Ω)
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω)
    (h_step_25427 : ∀ x ∈ Ω, ∃ᶠ y in 𝓝 x, g y ≠ 0) (hb : ∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ C * ‖g y‖)
    (p : Fin e → ℂ) (hp : p ∈ Ω) :
    ∃ δ > 0, ∃ F : (Fin e → ℂ) → ℂ, ball p δ ⊆ Ω ∧ DifferentiableOn ℂ F (ball p δ) ∧
      ∀ x ∈ ball p δ, g x ≠ 0 → F x = f x / g x := by
  classical
  obtain ⟨r, hr, h_step_20552⟩ := Metric.isOpen_iff.1 h_step_54887 p hp
  obtain ⟨z, h_step_5611, hz⟩ := ((h_step_25427 p hp).and_eventually (ball_mem_nhds p hr)).exists
  obtain ⟨w, hw⟩ : ∃ w, w = z - p := ⟨_, rfl⟩
  have h_step_19795 : Continuous fun t : ℂ => p + t • w := continuous_const.add (continuous_id.smul continuous_const)
  have h_step_43265 : IsOpen {t : ℂ | p + t • w ∈ ball p r} := isOpen_ball.preimage h_step_19795
  have h_step_3241 : IsPreconnected {t : ℂ | p + t • w ∈ ball p r} := (convex_complex_mem_lem_2 (convex_ball p r) p w).isPreconnected
  have h_step_56053 : (0:ℂ) ∈ {t : ℂ | p + t • w ∈ ball p r} := by simp [hr]
  have h_step_17611 : (1:ℂ) ∈ {t : ℂ | p + t • w ∈ ball p r} := by simp [hw]; rw [← dist_eq_norm]; exact hz
  have hφ : DifferentiableOn ℂ (fun t : ℂ => g (p + t • w)) {t : ℂ | p + t • w ∈ ball p r} :=
    (hg.mono h_step_20552).comp ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn
      (fun t ht => ht)
  have hiso : ∀ᶠ t in 𝓝[≠] (0:ℂ), g (p + t • w) ≠ 0 := by
    rcases ((hφ.analyticOnNhd h_step_43265) 0 h_step_56053).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := (hφ.analyticOnNhd h_step_43265).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_3241 h_step_56053 h h_step_17611
      apply h_step_5611
      simpa [hw] using this
    · exact h
  obtain ⟨ρ₀, h_step_8417, h_step_27825⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hiso)
  have hw1 : (‖w‖ + 1) ≠ 0 := by positivity
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, R₁ = r / (2 * (‖w‖ + 1)) := ⟨_, rfl⟩
  have h_step_47649 : 0 < R₁ := by rw [hR₁]; positivity
  have hm : 0 < min ρ₀ R₁ := lt_min h_step_8417 h_step_47649
  obtain ⟨ρ, h_step_44124⟩ : ∃ ρ : ℝ, ρ = min ρ₀ R₁ / 2 := ⟨_, rfl⟩
  have h_step_4685 : 0 < ρ := by rw [h_step_44124]; positivity
  have h_step_28765 : ρ < ρ₀ := by have := min_le_left ρ₀ R₁; rw [h_step_44124]; linarith
  have h_step_49983 : ρ < R₁ := by have := min_le_right ρ₀ R₁; rw [h_step_44124]; linarith
  have h_step_39849 : ∀ x : Fin e → ℂ, ∀ t : ℂ, ‖x - p‖ < r / 2 → ‖t‖ < R₁ → x + t • w ∈ ball p r := by
    intro x t hx ht
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖t • w‖ ≤ r / 2 := by
      rw [norm_smul]
      calc ‖t‖ * ‖w‖ ≤ R₁ * (‖w‖ + 1) := by
            nlinarith [mul_le_mul_of_nonneg_right ht.le (norm_nonneg w), norm_nonneg t, norm_nonneg w]
        _ = r / 2 := by rw [hR₁, div_mul_eq_mul_div, mul_div_mul_right _ _ hw1]
    calc ‖x + t • w - p‖ = ‖(x - p) + t • w‖ := by congr 1; abel
      _ ≤ ‖x - p‖ + ‖t • w‖ := norm_add_le _ _
      _ < r := by linarith
  have h_step_52952 : IsOpen (Ω ∩ g ⁻¹' {0}ᶜ) := hg.continuousOn.isOpen_inter_preimage h_step_54887 isOpen_compl_singleton
  have hSc : IsCompact ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) := (isCompact_sphere 0 ρ).image h_step_19795
  have h_step_19168 : (fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ ⊆ Ω ∩ g ⁻¹' {0}ᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    have aux_sym_1982 : ‖t‖ = ρ := mem_sphere_zero_iff_norm.1 ht
    refine ⟨h_step_20552 (h_step_39849 p t (by rw [sub_self, norm_zero]; positivity) (by rw [aux_sym_1982]; exact h_step_49983)), ?_⟩
    have aux_sym_8036 : t ≠ 0 := by rintro rfl; rw [norm_zero] at aux_sym_1982; linarith
    exact h_step_27825 t (by rw [mem_ball_zero_iff, aux_sym_1982]; exact h_step_28765) aux_sym_8036
  obtain ⟨ε, hε, h_step_21131⟩ := hSc.exists_thickening_subset_open h_step_52952 h_step_19168
  have h_step_28536 : cthickening (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) ⊆ Ω ∩ g ⁻¹' {0}ᶜ :=
    (cthickening_subset_thickening' hε (by linarith) _).trans h_step_21131
  have h_step_23017 : IsCompact (cthickening (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ)) := hSc.cthickening
  obtain ⟨K, hK⟩ : ∃ K : (Fin e → ℂ) → ℂ, K = fun y => f y / g y := ⟨_, rfl⟩
  have h_step_13652 : DifferentiableOn ℂ K (Ω ∩ g ⁻¹' {0}ᶜ) := fun y hy => by
    rw [hK]
    have h := ((hf y hy.1).mul ((hg y hy.1).inv hy.2)).mono (inter_subset_left (t := g ⁻¹' {0}ᶜ))
    simp only [div_eq_mul_inv]
    exact h
  obtain ⟨M, hM⟩ := h_step_23017.exists_bound_of_continuousOn (h_step_13652.continuousOn.mono h_step_28536)
  have h_step_42453 : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 → ∀ t ∈ sphere (0:ℂ) ρ,
      ball (x + t • w) (ε / 4) ⊆ cthickening (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) := by
    intro x hx t ht y hy
    refine Metric.mem_cthickening_of_dist_le y (p + t • w) (ε / 2) ((fun t : ℂ => p + t • w) '' sphere (0:ℂ) ρ) ⟨t, ht, rfl⟩ ?_
    have h1 : dist (x + t • w) (p + t • w) < ε / 4 := by
      rw [dist_eq_norm, add_sub_add_right_eq_sub]; exact hx
    have h2 : dist y (x + t • w) < ε / 4 := mem_ball.1 hy
    linarith [dist_triangle y (x + t • w) (p + t • w)]
  have aux_sym_7472 : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 → ∀ t ∈ sphere (0:ℂ) ρ, x + t • w ∈ Ω ∩ g ⁻¹' {0}ᶜ :=
    fun x hx t ht => h_step_28536 (h_step_42453 x hx t ht (mem_ball_self (by positivity)))
  have hfd : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 → ∀ t ∈ sphere (0:ℂ) ρ,
      ‖fderiv ℂ K (x + t • w)‖ ≤ M / (ε / 4 / 2) := by
    intro x hx t ht
    refine complex_deriv_le_of_dist_lem_7 (by positivity) ?_ ?_
    · exact h_step_13652.mono ((h_step_42453 x hx t ht).trans h_step_28536)
    · exact fun z hz => hM z (h_step_42453 x hx t ht hz)
  obtain ⟨F, hF⟩ : ∃ F : (Fin e → ℂ) → ℂ,
      F = fun x => ((2 * (Real.pi : ℂ) * I))⁻¹ • ∮ t in C(0, ρ), t⁻¹ • K (x + t • w) := ⟨_, rfl⟩
  have aux_sym_7610 : ∀ θ : ℝ, circleMap 0 ρ θ ∈ sphere (0:ℂ) ρ := fun θ => circleMap_mem_sphere 0 h_step_4685.le θ
  have h_step_17102 : ∀ θ : ℝ, circleMap 0 ρ θ ≠ 0 := fun θ => circleMap_ne_center h_step_4685.ne'
  have hdc : deriv (circleMap 0 ρ) = fun θ => circleMap 0 ρ θ * I := funext (deriv_circleMap 0 ρ)
  have h_step_37781 : Continuous (deriv (circleMap 0 ρ)) := by
    rw [hdc]; exact (continuous_circleMap 0 ρ).mul continuous_const
  have h_step_46863 : Continuous fun θ : ℝ => (circleMap 0 ρ θ)⁻¹ := (continuous_circleMap 0 ρ).inv₀ h_step_17102
  have h_step_32086 : ∀ x : Fin e → ℂ, ‖x - p‖ < ε / 4 →
      Continuous fun θ : ℝ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ)⁻¹ • K (x + circleMap 0 ρ θ • w)) := by
    intro x hx
    have hKc : Continuous fun θ : ℝ => K (x + circleMap 0 ρ θ • w) :=
      h_step_13652.continuousOn.comp_continuous (continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const))
        (fun θ => aux_sym_7472 x hx _ (aux_sym_7610 θ))
    exact h_step_37781.smul (h_step_46863.smul hKc)
  have h_step_55963 : ∀ x₀ : Fin e → ℂ, ‖x₀ - p‖ < ε / 8 → DifferentiableAt ℂ F x₀ := by
    intro x₀ hx₀
    have hsub : ∀ x ∈ ball x₀ (ε / 8), ‖x - p‖ < ε / 4 := fun x hx => by
      have h1 : ‖x - x₀‖ < ε / 8 := by rw [← dist_eq_norm]; exact mem_ball.1 hx
      calc ‖x - p‖ = ‖(x - x₀) + (x₀ - p)‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀ - p‖ := norm_add_le _ _
        _ < ε / 4 := by linarith
    have h_step_13169 : ‖x₀ - p‖ < ε / 4 := by linarith
    have hderiv := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := MeasureTheory.volume)
      (a := 0) (b := 2 * Real.pi)
      (F := fun x θ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ)⁻¹ • K (x + circleMap 0 ρ θ • w)))
      (F' := fun x θ => deriv (circleMap 0 ρ) θ • ((circleMap 0 ρ θ)⁻¹ • fderiv ℂ K (x + circleMap 0 ρ θ • w)))
      (x₀ := x₀) (bound := fun _ => ρ * (ρ⁻¹ * (M / (ε / 4 / 2))))
      (ball_mem_nhds x₀ (by positivity : (0:ℝ) < ε / 8))
      (Filter.eventually_of_mem (ball_mem_nhds x₀ (by positivity : (0:ℝ) < ε / 8)) fun x hx => (h_step_32086 x (hsub x hx)).aestronglyMeasurable)
      ((h_step_32086 x₀ h_step_13169).intervalIntegrable 0 (2 * Real.pi))
      (by
        refine (h_step_37781.aestronglyMeasurable).smul ((h_step_46863.aestronglyMeasurable).smul ?_)
        exact ((measurable_fderiv ℂ K).comp (continuous_const.add
          ((continuous_circleMap 0 ρ).smul continuous_const)).measurable).aestronglyMeasurable)
      (MeasureTheory.ae_of_all _ fun θ _ x hx => by
        rw [norm_smul, norm_smul, hdc, norm_mul, norm_circleMap_zero, norm_inv, norm_circleMap_zero, norm_I,
          mul_one, abs_of_pos h_step_4685]
        gcongr
        exact hfd x (hsub x hx) _ (aux_sym_7610 θ))
      intervalIntegrable_const
      (MeasureTheory.ae_of_all _ fun θ _ x hx => by
        have hy := aux_sym_7472 x (hsub x hx) _ (aux_sym_7610 θ)
        have hK' : HasFDerivAt K (fderiv ℂ K (x + circleMap 0 ρ θ • w)) (x + circleMap 0 ρ θ • w) :=
          (h_step_13652.differentiableAt (h_step_52952.mem_nhds hy)).hasFDerivAt
        have aux_sym_6778 : HasFDerivAt (fun x : Fin e → ℂ => x + circleMap 0 ρ θ • w)
            (ContinuousLinearMap.id ℂ (Fin e → ℂ)) x := (hasFDerivAt_id x).add_const _
        have h3 := ((hK'.comp x aux_sym_6778).const_smul (circleMap 0 ρ θ)⁻¹).const_smul (deriv (circleMap 0 ρ) θ)
        rw [ContinuousLinearMap.comp_id] at h3
        exact h3)
    have h4 := hderiv.const_smul ((2 * (Real.pi : ℂ) * I))⁻¹
    rw [hF]
    exact h4.differentiableAt
  refine ⟨min (ε / 8) (r / 2), lt_min (by positivity) (by positivity), F, ?_, ?_, ?_⟩
  · exact (ball_subset_ball ((min_le_right _ _).trans (by linarith))).trans h_step_20552
  · intro x hx
    have h1 : ‖x - p‖ < ε / 8 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _)
    exact (h_step_55963 x h1).differentiableWithinAt
  · intro x hx hgx
    have h_step_23563 : ‖x - p‖ < ε / 8 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_left _ _)
    have hx2 : ‖x - p‖ < r / 2 := by
      rw [← dist_eq_norm]; exact lt_of_lt_of_le (mem_ball.1 hx) (min_le_right _ _)
    have h_step_28230 : ‖x - p‖ < ε / 4 := by linarith
    have hmaps : MapsTo (fun t : ℂ => x + t • w) (ball (0:ℂ) R₁) Ω := fun t ht =>
      h_step_20552 (h_step_39849 x t hx2 (by simpa using ht))
    have hcx : Continuous fun t : ℂ => x + t • w := continuous_const.add (continuous_id.smul continuous_const)
    have hdx : DifferentiableOn ℂ (fun t : ℂ => x + t • w) (ball (0:ℂ) R₁) :=
      ((differentiable_const _).add (differentiable_id.smul_const _)).differentiableOn
    have key := complex_eq_of_deriv_eventually_lem (φ := fun t => f (x + t • w)) (ψ := fun t => g (x + t • w)) h_step_4685 h_step_49983
      (hf.comp hdx hmaps) (hg.comp hdx hmaps) (by simpa using hgx)
      (fun t ht => (aux_sym_7472 x h_step_28230 t ht).2)
      (fun t ht => by
        obtain ⟨C, hC⟩ := hb _ (hmaps ht)
        exact ⟨C, (hcx.tendsto t).eventually hC⟩)
    rw [hF]
    simp only [hK]
    simpa using key

theorem complex_deriv_le_lem_13 : ∀ e (Ω : Set (Fin e → ℂ)) (f g : (Fin e → ℂ) → ℂ), IsOpen Ω → IsPreconnected Ω →
    DifferentiableOn ℂ f Ω → DifferentiableOn ℂ g Ω → (∃ x ∈ Ω, g x ≠ (0 : ℂ)) →
    (∀ x ∈ Ω, ∃ C : ℝ, ∀ᶠ y in nhds x, ‖f y‖ ≤ C * ‖g y‖) →
    ∃ q, DifferentiableOn ℂ q Ω ∧ ∀ x ∈ Ω, f x = q x * g x := by
  intro e Ω f g h_step_54887 h_step_12014 hf hg aux_sym_8036 hb
  classical
  have h_step_25427 := frequently_nhds_ne_zero_of_complex_lem_2 h_step_54887 h_step_12014 hg aux_sym_8036
  obtain ⟨q, hq⟩ : ∃ q : (Fin e → ℂ) → ℂ, q = fun x => limUnder (𝓝[{y | g y ≠ 0}] x) (fun y => f y / g y) :=
    ⟨_, rfl⟩
  have hloc : ∀ p ∈ Ω, ∃ δ > 0, ∃ F : (Fin e → ℂ) → ℂ, ball p δ ⊆ Ω ∧ DifferentiableOn ℂ F (ball p δ) ∧
      (∀ x ∈ ball p δ, g x ≠ 0 → F x = f x / g x) ∧ ∀ x ∈ ball p δ, q x = F x := by
    intro p hp
    obtain ⟨δ, hδ, F, hsub, h_step_55963, h_step_47360⟩ := complex_deriv_ne_zero_of_eventually_lem h_step_54887 hf hg h_step_25427 hb p hp
    refine ⟨δ, hδ, F, hsub, h_step_55963, h_step_47360, fun x hx => ?_⟩
    have h_step_30220 := hsub hx
    haveI : (𝓝[{y | g y ≠ 0}] x).NeBot := frequently_iff_neBot.1 (h_step_25427 x h_step_30220)
    have hFc : ContinuousAt F x := (h_step_55963.differentiableAt (isOpen_ball.mem_nhds hx)).continuousAt
    have ht : Tendsto (fun y => f y / g y) (𝓝[{y | g y ≠ 0}] x) (𝓝 (F x)) := by
      refine (hFc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[{y | g y ≠ 0}] x, y ∈ ball p δ := nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx)
      filter_upwards [h1, self_mem_nhdsWithin] with y hy hgy
      exact h_step_47360 y hy hgy
    rw [hq]
    exact ht.limUnder_eq
  refine ⟨q, fun p hp => ?_, fun x hx => ?_⟩
  · obtain ⟨δ, hδ, F, hsub, h_step_55963, h_step_47360, h_step_37999⟩ := hloc p hp
    have heq : q =ᶠ[𝓝 p] F := Filter.eventually_of_mem (ball_mem_nhds p hδ) h_step_37999
    exact ((h_step_55963.differentiableAt (ball_mem_nhds p hδ)).congr_of_eventuallyEq heq).differentiableWithinAt
  · by_cases hgx : g x = 0
    · obtain ⟨C, hC⟩ := hb x hx
      have h1 := hC.self_of_nhds
      rw [hgx, norm_zero, mul_zero] at h1
      rw [hgx, mul_zero]
      exact norm_le_zero_iff.1 h1
    · obtain ⟨δ, hδ, F, hsub, h_step_55963, h_step_47360, h_step_37999⟩ := hloc x hx
      rw [h_step_37999 x (mem_ball_self hδ), h_step_47360 x (mem_ball_self hδ) hgx, div_mul_cancel₀ _ hgx]

end h_step_14761

theorem aux_lem_10749 : auxDef_9049 := complex_deriv_le_lem_13

end aux_sym_6671.aux_sym_6529
