import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace ComplexAnalyticNs136

variable {n : ℕ}

def matrix_linear_prop_of_mvpoly_poly_lem_16 (a ξ : Space2 (n + 1)) : ℂ := ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)

def absDef_32 : Space2 (n + 1) := Pi.single 0 1

lemma polynomial_rings_eq_lem_3152 (a ξ : Space2 (n + 1)) (t : ℂ) : matrix_linear_prop_of_mvpoly_poly_lem_16 a (ξ + t • absDef_32) = matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ + t := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, absDef_32, Fin.succ_ne_zero]
  ring

lemma diff_norm_eq_lem_4 (t : ℂ) : ‖t • (absDef_32 : Space2 (n + 1))‖ = ‖t‖ := by
  rw [norm_smul, absDef_32, Pi.norm_single, norm_one, mul_one]

lemma diff_cont_eq_lem_10 (a : Space2 (n + 1)) : Differentiable ℂ (matrix_linear_prop_of_mvpoly_poly_lem_16 a) := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  fun_prop

lemma cont_abs_ne_zero_lem_4 (a : Space2 (n + 1)) : Continuous (matrix_linear_prop_of_mvpoly_poly_lem_16 a) := (diff_cont_eq_lem_10 a).continuous

lemma abs_mem_lem (a : Space2 (n + 1)) {O : Set (Space2 (n + 1))} (hO : IsOpen O) {ξ : Space2 (n + 1)}
    (hξ : ξ ∈ O) : ξ ∈ closure {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0} := by
  have ht : Tendsto (fun t : ℂ => ξ + t • (absDef_32 : Space2 (n + 1))) (𝓝[≠] 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℂ => ξ + t • (absDef_32 : Space2 (n + 1))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ξ + t • absDef_32 ∈ O := ht.eventually (hO.mem_nhds hξ)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ -matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ := by
    by_cases h : matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · exact (eventually_ne_nhds (by intro h'; apply h; linear_combination h')).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨h1, ?_⟩
  rw [polynomial_rings_eq_lem_3152]
  intro h
  exact h2 (by linear_combination h)

lemma complex_analytic_eq_zero_of_cont_lem_2 (a : Space2 (n + 1)) {O : Set (Space2 (n + 1))} (hO : IsOpen O)
    {G : Space2 (n + 1) → ℂ} (hG : ContinuousOn G O) (h0 : ∀ η ∈ O, matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0 → G η = 0)
    {ξ : Space2 (n + 1)} (hξ : ξ ∈ O) : G ξ = 0 := by
  have hc : ContinuousWithinAt G {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0} ξ := (hG ξ hξ).mono (sep_subset _ _)
  have hm := hc.mem_closure_image (abs_mem_lem a hO hξ)
  have hsub : G '' {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0} ⊆ {0} := by
    rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
    exact h0 η h1 h2
  simpa using closure_mono hsub hm

lemma log_exp_le_of_tendsto_lem (a : Space2 (n + 1)) {ξ : Space2 (n + 1)} (hl : matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝 ξ, ‖matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖ < ρ / 4 ∧ dist z ξ < ρ / 4 := by
  have ht := (cont_abs_ne_zero_lem_4 a).tendsto ξ
  rw [hl] at ht
  have h1 : ∀ᶠ z in 𝓝 ξ, ‖matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖ < ρ / 4 := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  exact h1.and (Metric.ball_mem_nhds ξ (by positivity))

lemma core_arithmetic_eq_lem_3954 (a z ξ : Space2 (n + 1)) {ρ : ℝ} (h_log_norm_hyp_2 : ‖matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖ < ρ / 4) (h_norm_lt_hyp_44 : dist z ξ < ρ / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ / 2)) : z + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • absDef_32 ∈ ball ξ ρ := by
  rw [mem_ball, dist_eq_norm] at *
  rw [sub_zero] at ht
  calc ‖z + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • absDef_32 - ξ‖ = ‖(z - ξ) + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • absDef_32‖ := by congr 1; abel
    _ ≤ ‖z - ξ‖ + ‖t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖ := by rw [← diff_norm_eq_lem_4 (n := n)]; exact norm_add_le          _ _
    _ ≤ ‖z - ξ‖ + (‖t‖ + ‖matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖) := by gcongr; exact norm_sub_le _ _
    _ < ρ / 4 + (ρ / 2 + ρ / 4) := by gcongr
    _ = ρ := by ring

lemma diff_eq_lem_86 (a z : Space2 (n + 1)) (t : ℂ) : matrix_linear_prop_of_mvpoly_poly_lem_16 a (z + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • absDef_32) = t := by
  rw [polynomial_rings_eq_lem_3152]; ring

lemma diff_eq_lem_78 (a z : Space2 (n + 1)) :
    Differentiable ℂ (fun t : ℂ => z + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • (absDef_32 : Space2 (n + 1))) := by
  fun_prop

lemma artin_galois_prop_of_galois_matrix_lem (a : Space2 (n + 1)) {O : Set (Space2 (n + 1))} (hO : IsOpen O)
    {h : Space2 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, matrix_linear_prop_of_mvpoly_poly_lem_16 a η = 0 → h η = 0)
    {ξ : Space2 (n + 1)} (hξ : ξ ∈ O) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ ball ξ r ∩ {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0}, ‖h z / matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖ ≤ M := by
  have hc : ContinuousAt h ξ := hd.continuousOn.continuousAt (hO.mem_nhds hξ)
  by_cases hl : matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ = 0
  · obtain ⟨R, hR, h_step_hyp_18912⟩ := Metric.isOpen_iff.mp hO ξ hξ
    obtain ⟨R', hR', h_step_hyp_36752⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    set ρ := min R R' with h_step_hyp_49854
    have hρ : 0 < ρ := lt_min hR hR'
    have hball : ∀ w ∈ ball ξ ρ, w ∈ O ∧ ‖h w‖ ≤ 1 := by
      intro w hw
      refine ⟨h_step_hyp_18912 (ball_subset_ball (min_le_left _ _) hw), ?_⟩
      have := h_step_hyp_36752 (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
      rw [dist_eq_norm, hz ξ hξ hl, sub_zero] at this
      exact this.le
    obtain ⟨r, hr, core_arithmetic_eq_lem_22782⟩ := Metric.eventually_nhds_iff_ball.mp (log_exp_le_of_tendsto_lem a hl hρ)
    refine ⟨r, hr, 1 / (ρ / 2), fun z hz' => ?_⟩
    obtain ⟨h_log_norm_hyp_2, h_norm_lt_hyp_44⟩ := core_arithmetic_eq_lem_22782 z hz'.1
    set φ : ℂ → ℂ := fun t => h (z + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • absDef_32) with hφ
    have hmem := fun t (ht : t ∈ ball (0 : ℂ) (ρ / 2)) => core_arithmetic_eq_lem_3954 a z ξ h_log_norm_hyp_2 h_norm_lt_hyp_44 ht
    have h_diff_hyp_44 : DifferentiableOn ℂ φ (ball 0 (ρ / 2)) :=
      (hd.mono (fun w hw => (hball w hw).1)).comp (diff_eq_lem_78 a z).differentiableOn hmem
    have h_ne_zero_hyp_34 : φ 0 = 0 := by
      apply hz _ (hball _ (hmem 0 (mem_ball_self (by positivity)))).1
      exact diff_eq_lem_86 a z 0
    have hmaps : MapsTo φ (ball 0 (ρ / 2)) (closedBall (φ 0) 1) := by
      intro t ht
      rw [mem_closedBall, h_ne_zero_hyp_34, dist_zero_right]
      exact (hball _ (hmem t ht)).2
    have core_arithmetic_prop_lem_2620 : matrix_linear_prop_of_mvpoly_poly_lem_16 a z ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.norm_dslope_le_div_of_mapsTo_ball h_diff_hyp_44 hmaps core_arithmetic_prop_lem_2620
    rw [dslope_of_ne _ hz'.2.2, slope_def_module, h_ne_zero_hyp_34, sub_zero, sub_zero] at key
    have h_step_hyp_53272 : φ (matrix_linear_prop_of_mvpoly_poly_lem_16 a z) = h z := by simp [hφ]
    rw [h_step_hyp_53272, smul_eq_mul, inv_mul_eq_div] at key
    exact key
  · have hq : ContinuousAt (fun η => h η / matrix_linear_prop_of_mvpoly_poly_lem_16 a η) ξ := hc.div (cont_abs_ne_zero_lem_4 a).continuousAt hl
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ z in 𝓝 ξ, ‖h z / matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖ < ‖h ξ / matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ‖ + 1 :=
      hq.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, core_arithmetic_eq_lem_22782⟩ := Metric.eventually_nhds_iff_ball.mp matrix_linear_eq_of_mvpoly_poly_lem_12
    exact ⟨r, hr, _, fun z hz' => (core_arithmetic_eq_lem_22782 z hz'.1).le⟩

lemma diff_on_diff_exists_lem_12 (h_eq_hyp_310 : IsDiffOnDiffNormExistsPred14) (a : Space2 (n + 1)) {O : Set (Space2 (n + 1))} (hO : IsOpen O)
    {h : Space2 (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, matrix_linear_prop_of_mvpoly_poly_lem_16 a η = 0 → h η = 0) :
    ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = matrix_linear_prop_of_mvpoly_poly_lem_16 a η * G η := by
  have h_diff_hyp_96 : DifferentiableOn ℂ (fun η => h η / matrix_linear_prop_of_mvpoly_poly_lem_16 a η) {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0} := by
    have : DifferentiableOn ℂ (fun η => h η * (matrix_linear_prop_of_mvpoly_poly_lem_16 a η)⁻¹) {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0} :=
      (hd.mono (sep_subset _ _)).mul
        ((diff_cont_eq_lem_10 a).differentiableOn.inv (fun η hη => hη.2))
    simpa only [div_eq_mul_inv] using this
  obtain ⟨G, hG, h_step_hyp_26470⟩ := h_eq_hyp_310 (n + 1) O (matrix_linear_prop_of_mvpoly_poly_lem_16 a) (fun η => h η / matrix_linear_prop_of_mvpoly_poly_lem_16 a η) hO
    (diff_cont_eq_lem_10 a).differentiableOn (fun ξ hξ => abs_mem_lem a hO hξ) h_diff_hyp_96 (by
      intro ξ hξ
      obtain ⟨r, hr, M, hM⟩ := artin_galois_prop_of_galois_matrix_lem a hO hd hz hξ
      refine ⟨r, hr, ?_⟩
      calc ∫⁻ z in ball ξ r ∩ {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0}, ‖h z / matrix_linear_prop_of_mvpoly_poly_lem_16 a z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ r ∩ {η ∈ O | matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0}, ENNReal.ofReal M ^ 2 := by
            apply setLIntegral_mono measurable_const
            intro z hz'
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM z hz')
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp)
              (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top))
  refine ⟨G, hG, fun η hη => ?_⟩
  have := complex_analytic_eq_zero_of_cont_lem_2 a hO (G := fun η => h η - matrix_linear_prop_of_mvpoly_poly_lem_16 a η * G η)
    (hd.continuousOn.sub ((cont_abs_ne_zero_lem_4 a).continuousOn.mul hG.continuousOn))
    (fun η hη hl => by
      show h η - matrix_linear_prop_of_mvpoly_poly_lem_16 a η * G η = 0
      rw [h_step_hyp_26470 ⟨hη, hl⟩]
      field_simp
      ring) hη
  exact sub_eq_zero.mp this

lemma convex_measure_eq_lem_3006 (a : Space2 (n + 1)) {O : Set (Space2 (n + 1))} (hO : IsOpen O)
    {h : Space2 (n + 1) → ℂ}
    (log_height_le_lem_26 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = matrix_linear_prop_of_mvpoly_poly_lem_16 a η ^ u * G η)
    {ξ : Space2 (n + 1)} (hξ : ξ ∈ O) (hl : matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ = 0) : ∀ᶠ η in 𝓝 ξ, h η = 0 := by
  obtain ⟨R, hR, h_step_hyp_18912⟩ := Metric.isOpen_iff.mp hO ξ hξ
  have hd : DifferentiableOn ℂ h O := by
    obtain ⟨G, hG, h_step_hyp_26470⟩ := log_height_le_lem_26 0
    exact hG.congr (fun η hη => by simpa using h_step_hyp_26470 η hη)
  filter_upwards [log_exp_le_of_tendsto_lem a hl hR] with z ⟨h_log_norm_hyp_2, h_norm_lt_hyp_44⟩
  set φ : ℂ → ℂ := fun t => h (z + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • absDef_32) with hφ
  have hmem := fun t (ht : t ∈ ball (0 : ℂ) (R / 2)) => h_step_hyp_18912 (core_arithmetic_eq_lem_3954 a z ξ h_log_norm_hyp_2 h_norm_lt_hyp_44 ht)
  have hφa : AnalyticOnNhd ℂ φ (ball 0 (R / 2)) :=
    (hd.comp (diff_eq_lem_78 a z).differentiableOn hmem).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by positivity)
  have htop : analyticOrderAt φ 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr (fun u => ?_)
    rw [natCast_le_analyticOrderAt (hφa 0 h0)]
    obtain ⟨G, hG, h_step_hyp_26470⟩ := log_height_le_lem_26 u
    refine ⟨fun t => G (z + (t - matrix_linear_prop_of_mvpoly_poly_lem_16 a z) • absDef_32),
      (hG.comp (diff_eq_lem_78 a z).differentiableOn hmem).analyticOnNhd isOpen_ball 0 h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [hφ, sub_zero, smul_eq_mul]
    rw [h_step_hyp_26470 _ (hmem t ht), diff_eq_lem_86]
  rw [analyticOrderAt_eq_top] at htop
  have witt_subspace_eq_zero_lem_174 := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (R / 2)).isPreconnected h0 htop
  have core_arithmetic_prop_lem_2620 : matrix_linear_prop_of_mvpoly_poly_lem_16 a z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]; linarith
  have := witt_subspace_eq_zero_lem_174 core_arithmetic_prop_lem_2620
  simpa [hφ] using this

lemma polynomial_rings_eq_of_mvpoly_poly_lem_526 {m : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (F : Fin (n + 1) → MvPolynomial (Fin m) ℂ)
    (η : Space2 m) : MvPolynomial.eval η (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval η (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma mvpoly_poly_ne_zero_lem_8 {X : Type} (U : MatrixLinearNs626 X (n + 1)) (a : Space2 (n + 1))
    (polynomial_rings_eq_lem_5442 : (U.slice a).Δ ≠ 0) : ∃ ξ : Space2 (n + 1), matrix_linear_prop_of_mvpoly_poly_lem_16 a ξ = 0 ∧ MvPolynomial.eval ξ U.Δ ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : Space2 n, MvPolynomial.eval η (U.slice a).Δ ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    exact polynomial_rings_eq_lem_5442 (MvPolynomial.funext (fun η => by simpa using core_arithmetic_eq_lem_7230 η))
  refine ⟨Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η, by simp [matrix_linear_prop_of_mvpoly_poly_lem_16], ?_⟩
  convert hη using 1
  simp only [MatrixLinearNs626.slice]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_526]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end ComplexAnalyticNs136

theorem ComplexAnalyticNs136 : IsMatrixLinearEqPred460 := by
  intro l n X _ U a f hU hf
  obtain ⟨hpc, hcard, -, hloc, h_step_hyp_59684, -, -, hcomp⟩ := l.deriv_sum_eq_of_analytic_lem (n + 1) X U hU
  have sumDef_264 : ∀ x, U.sum_eq_lem_32 a x = ComplexAnalyticNs136.matrix_linear_prop_of_mvpoly_poly_lem_16 a (U.p x) := fun x => rfl
  have h_coeff_eq_hyp_48 : ∀ x ∈ U.Ω, ∃ O σ, U.IsDiffOnDiffMemPred O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x hx
    obtain ⟨O, σ, hs, h1, h2, -⟩ := (h_step_hyp_59684 f).1 hf x hx
    exact ⟨O, σ, hs, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨O, σ, hs, h1, h2⟩ := h_coeff_eq_hyp_48 x hx
    have := ComplexAnalyticNs136.complex_analytic_eq_zero_of_cont_lem_2 a hs.1 (G := f ∘ σ) (hf O σ hs).continuousOn
      (fun η hη hl => by
        have h3 := hz (σ η) (hs.2.2 η hη).1
        rw [sumDef_264, (hs.2.2 η hη).2] at h3
        exact (mul_eq_zero.mp h3).resolve_left hl) h1
    simpa [h2] using this
  · intro polynomial_rings_eq_lem_5442
    have h_step_hyp_32146 : ∀ O σ, U.IsDiffOnDiffMemPred O σ →
        ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, f (σ η) = ComplexAnalyticNs136.matrix_linear_prop_of_mvpoly_poly_lem_16 a η * G η := by
      intro O σ hs
      refine ComplexAnalyticNs136.diff_on_diff_exists_lem_12 l.val_fld_2378 a hs.1 (hf O σ hs) (fun η hη hl => ?_)
      refine polynomial_rings_eq_lem_5442 _ ⟨(hs.2.2 η hη).1, ?_⟩
      rw [(hs.2.2 η hη).2]
      exact sub_eq_zero.mp hl
    set S' : Set X := {y | y ∈ U.Ω ∧ U.sum_eq_lem_32 a y ≠ 0} with hS'
    have h_mem_hyp_3486 : S' ⊆ U.Ω := fun y hy => hy.1
    let g : X → ℂ := fun x => limUnder (𝓝[S'] x) (fun y => f y / U.sum_eq_lem_32 a y)
    have hg : ∀ O σ, U.IsDiffOnDiffMemPred O σ → ∀ G, DifferentiableOn ℂ G O →
        (∀ η ∈ O, f (σ η) = ComplexAnalyticNs136.matrix_linear_prop_of_mvpoly_poly_lem_16 a η * G η) → ∀ ξ ∈ O, g (σ ξ) = G ξ := by
      intro O σ hs G hG h_step_hyp_26470 ξ hξ
      have hx := hs.2.2 ξ hξ
      have : (𝓝[S'] (σ ξ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have polynomial_rings_eq_lem_148 := ComplexAnalyticNs136.abs_mem_lem a hs.1 hξ
        have hc : ContinuousWithinAt σ {η ∈ O | ComplexAnalyticNs136.matrix_linear_prop_of_mvpoly_poly_lem_16 a η ≠ 0} ξ :=
          (hs.2.1 ξ hξ).mono (sep_subset _ _)
        refine closure_mono ?_ (hc.mem_closure_image polynomial_rings_eq_lem_148)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hs.2.2 η h1).1, by rw [sumDef_264, (hs.2.2 η h1).2]; exact h2⟩
      apply Filter.Tendsto.limUnder_eq
      have matrix_linear_exists_lem_288 : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
        have := hpc (σ ξ) hx.1
        rw [ContinuousWithinAt, hx.2] at this
        exact this
      have h_le_hyp_1668 : Tendsto (G ∘ U.p) (𝓝[U.Ω] (σ ξ)) (𝓝 (G ξ)) :=
        ((hG.continuousOn.continuousAt (hs.1.mem_nhds hξ)).tendsto).comp matrix_linear_exists_lem_288
      refine (h_le_hyp_1668.mono_left (nhdsWithin_mono _ h_mem_hyp_3486)).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), σ (U.p y) = y := hloc O σ hs ξ hξ
      have h2 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), U.p y ∈ O := matrix_linear_exists_lem_288 (hs.1.mem_nhds hξ)
      filter_upwards [nhdsWithin_mono _ h_mem_hyp_3486 h1, nhdsWithin_mono _ h_mem_hyp_3486 h2, self_mem_nhdsWithin]
        with y hy1 hy2 h_eq_hyp_7082
      have e := h_step_hyp_26470 _ hy2
      rw [hy1] at e
      have coeff_ne_zero_of_val_lem : U.sum_eq_lem_32 a y ≠ 0 := h_eq_hyp_7082.2
      rw [Function.comp_apply, eq_div_iff coeff_ne_zero_of_val_lem, e, sumDef_264]
      ring
    refine ⟨g, fun O σ hs => ?_, fun x hx => ?_⟩
    · obtain ⟨G, hG, h_step_hyp_26470⟩ := h_step_hyp_32146 O σ hs
      exact hG.congr (fun ξ hξ => hg O σ hs G hG h_step_hyp_26470 ξ hξ)
    · obtain ⟨O, σ, hs, h1, h2⟩ := h_coeff_eq_hyp_48 x hx
      obtain ⟨G, hG, h_step_hyp_26470⟩ := h_step_hyp_32146 O σ hs
      have e1 := h_step_hyp_26470 _ h1
      have e2 := hg O σ hs G hG h_step_hyp_26470 _ h1
      rw [h2] at e1 e2
      rw [e1, e2, sumDef_264]
  · intro polynomial_rings_eq_lem_5442 log_height_le_lem_26 x0 hx0
    by_contra coeff_ne_zero_of_val_lem
    set V : MatrixLinearNs626 X (n + 1) := ⟨connectedComponentIn U.Ω x0, U.p, U.Δ⟩ with h_step_hyp_56340
    have hV : V.IsMatrixLinearEqPred1430 := hcomp x0 hx0
    obtain ⟨-, h_card_hyp_154, -, -, -, -, h_step_hyp_40184, -⟩ := l.deriv_sum_eq_of_analytic_lem (n + 1) X V hV.1
    have h_scheme_hyp_2 : V.Ω ⊆ U.Ω := connectedComponentIn_subset _ _
    have h_mem_hyp_1548 : x0 ∈ V.Ω := mem_connectedComponentIn hx0
    obtain ⟨ξ, h_log_height_hyp_36, h_step_hyp_18166⟩ := ComplexAnalyticNs136.mvpoly_poly_ne_zero_lem_8 U a polynomial_rings_eq_lem_5442
    have IsPolyCoeffNatDegLePred6 : V.deg_ne_lem ≠ 0 := by
      rw [← h_card_hyp_154 (U.p x0) (hU.2.1 x0 hx0)]
      exact ((Set.ncard_pos (hV.1.2.2.2 _)).mpr ⟨x0, h_mem_hyp_1548, Set.mem_singleton _⟩).ne'
    obtain ⟨y, hyV, hyp⟩ : (V.abs_le_lem_6 ξ).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [h_card_hyp_154 ξ h_step_hyp_18166]; exact IsPolyCoeffNatDegLePred6)
    have hyp' : U.p y = ξ := hyp
    obtain ⟨O, σ, hs, h1, h2⟩ := h_coeff_eq_hyp_48 y (h_scheme_hyp_2 hyV)
    rw [hyp'] at h1 h2
    have h_step_hyp_33722 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧
        ∀ η ∈ O, (f ∘ σ) η = ComplexAnalyticNs136.matrix_linear_prop_of_mvpoly_poly_lem_16 a η ^ u * G η := by
      intro u
      obtain ⟨g, hg, IsSumExistsPred28⟩ := log_height_le_lem_26 u
      refine ⟨g ∘ σ, hg O σ hs, fun η hη => ?_⟩
      have := IsSumExistsPred28 _ (hs.2.2 η hη).1
      rw [sumDef_264, (hs.2.2 η hη).2] at this
      exact this
    have witt_subspace_eq_zero_lem_174 := ComplexAnalyticNs136.convex_measure_eq_lem_3006 a hs.1 h_step_hyp_33722 h1 h_log_height_hyp_36
    obtain ⟨r, hr, core_arithmetic_eq_lem_22782⟩ := Metric.eventually_nhds_iff_ball.mp (witt_subspace_eq_zero_lem_174.and (hs.1.mem_nhds h1))
    have h_le_hyp_2960 : σ '' ball ξ r ⊆ V.Ω := by
      have hpre : IsPreconnected (σ '' ball ξ r) :=
        (convex_ball ξ r).isPreconnected.image σ (hs.2.1.mono (fun η hη => (core_arithmetic_eq_lem_22782 η hη).2))
      have h_step_hyp_12714 : σ '' ball ξ r ⊆ U.Ω := by
        rintro _ ⟨η, hη, rfl⟩
        exact (hs.2.2 η (core_arithmetic_eq_lem_22782 η hη).2).1
      have := hpre.subset_connectedComponentIn ⟨ξ, mem_ball_self hr, h2⟩ h_step_hyp_12714
      rwa [← connectedComponentIn_eq hyV] at this
    have hvol : 0 < volume (V.p '' {x ∈ V.Ω | f x = 0}) := by
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ hr) (measure_mono ?_)
      intro η hη
      exact ⟨σ η, ⟨h_le_hyp_2960 ⟨η, hη, rfl⟩, (core_arithmetic_eq_lem_22782 η hη).1⟩, (hs.2.2 η (core_arithmetic_eq_lem_22782 η hη).2).2⟩
    have h_step_hyp_37848 : V.ComplexAnalyticNs154 f := fun O' σ' hs' => hf O' σ'
      ⟨hs'.1, hs'.2.1, fun η hη => ⟨h_scheme_hyp_2 (hs'.2.2 η hη).1, (hs'.2.2 η hη).2⟩⟩
    exact hvol.ne' (h_step_hyp_40184 isPreconnected_connectedComponentIn f h_step_hyp_37848 ⟨x0, h_mem_hyp_1548, coeff_ne_zero_of_val_lem⟩).2

end Arithmetic2.MilnorWood.Count2
