module

public import Proofs.ConvexMeasure.ConvexMeasureNs1146IntegrableMeasurableIntegral
public import Proofs.ConvexMeasure.ConvexMeasureNs1146IntegrableEqIntegral

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology Set Nat
open AnalyticZeroFree.ConvexMeasureNs1146

theorem integrable_iff_lem_2 {u : ℝ → ℝ} {s : Set ℝ} :
    IntegrableOn (fun t => (u t : ℂ)) s ↔ IntegrableOn u s :=
  ⟨fun h => by simpa using h.re, fun h => h.ofReal⟩

theorem convex_measure_eq_lem_4732 {R : Type*} [CommRing R] (r t : R) (n : ℕ) :
    (-r) ^ n * (-t) ^ n = (r * t) ^ n := by
  rw [← mul_pow, neg_mul_neg]

theorem integrable_eq_lem_84 {f : ℝ → ℝ} {σ σ' : ℝ} (hle : σ ≤ σ')
    (h : IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ => f t * rexp (-σ' * t)) (Ioi 0) := by
  have hc : Continuous (fun t : ℝ => rexp ((σ - σ') * t)) := by fun_prop
  have hm : AEStronglyMeasurable (fun t : ℝ => f t * rexp (-σ' * t))
      (volume.restrict (Ioi 0)) := by
    refine (h.aestronglyMeasurable.mul hc.aestronglyMeasurable).congr (ae_of_all _ fun t => ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  refine Integrable.mono h hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)

theorem integrable_lt_of_integral_lem {f : ℝ → ℝ} {F : ℂ → ℂ} {σ₀ σ₁ σ₂ t₀ : ℝ}
    (h₁₂ : σ₁ < σ₂)
    (hpos : ∀ t ≥ t₀, 0 ≤ f t)
    (hint : ∀ σ : ℝ, σ₁ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0))
    (hF : ∀ σ : ℝ, σ₀ < σ → σ < σ₂ → AnalyticAt ℂ F σ)
    (h_deriv_sum_hyp_4 : ∀ σ : ℝ, σ₁ < σ → σ < σ₂ →
      F σ = ∫ t in Set.Ioi (0 : ℝ), (f t : ℂ) * Complex.exp (-(σ : ℂ) * t)) :
    ∀ σ : ℝ, σ₀ < σ → IntegrableOn (fun t : ℝ => f t * rexp (-σ * t)) (Set.Ioi 0) := by
  intro σ h_le_hyp_11494
  by_contra h_log_height_hyp_40
  set S : Set ℝ := {τ | IntegrableOn (fun t : ℝ => f t * rexp (-τ * t)) (Ioi 0)} with hS
  have hbelow : ∀ τ ∈ S, σ < τ := fun τ hτ => by
    by_contra h
    exact h_log_height_hyp_40 (integrable_eq_lem_84 (not_lt.1 h) hτ)
  have coeff_ne_zero_of_val_lem : S.Nonempty := ⟨σ₁ + 1, hint _ (by linarith)⟩
  have hbdd : BddBelow S := ⟨σ, fun τ hτ => (hbelow τ hτ).le⟩
  set σs := sInf S with h_step_hyp_5562
  have h_ne_zero_hyp_1246 : σ ≤ σs := le_csInf coeff_ne_zero_of_val_lem (fun τ hτ => (hbelow τ hτ).le)
  have hgt : ∀ τ : ℝ, σs < τ → τ ∈ S := fun τ hτ => by
    obtain ⟨τ', h_step_hyp_2044, hτ'⟩ := exists_lt_of_csInf_lt coeff_ne_zero_of_val_lem hτ
    exact integrable_eq_lem_84 hτ'.le h_step_hyp_2044
  have h_le_hyp_11204 : σs ≤ σ₁ := by
    by_contra h
    have hmem : (σ₁ + σs) / 2 ∈ S := hint _ (by linarith)
    have := csInf_le hbdd hmem
    linarith
  have h_lt_hyp_1998 : σs < σ₂ := lt_of_le_of_lt h_le_hyp_11204 h₁₂
  set g : ℝ → ℂ := fun t => (f t : ℂ) with h_step_hyp_44526
  have hgint : ∀ τ : ℝ, σs < τ →
      IntegrableOn (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := fun τ hτ => by
    have hc : (fun t : ℝ => g t * Complex.exp (-(τ : ℂ) * t)) =
        fun t => ((f t * rexp (-τ * t) : ℝ) : ℂ) := by
      funext t
      simp only [h_step_hyp_44526]
      push_cast
      ring_nf
    rw [hc]
    exact integrable_iff_lem_2.2 (hgt τ hτ)
  have h_mem_hyp_2302 : AnalyticOnNhd ℂ (integrableMeasurableIntegralDef g) {s : ℂ | σs < s.re} :=
    (diff_on_diff_lt_of_integrable_lem hgint).analyticOnNhd (integrable_abs_lt_lem σs)
  have h_step_hyp_10040 : ∀ x : ℝ, AnalyticAt ℝ (fun y : ℝ => (y : ℂ)) x := fun x => by
    rw [show (fun y : ℝ => (y : ℂ)) = ⇑Complex.ofRealCLM from
      funext fun y => (Complex.ofRealCLM_apply y).symm]
    exact Complex.ofRealCLM.analyticAt x
  have h_eq_hyp_6764 : ∀ x : ℝ, σs < x → x < σ₂ → F x = integrableMeasurableIntegralDef g x := by
    have h1 : AnalyticOnNhd ℝ (fun x : ℝ => F x) (Ioo σs σ₂) := fun x hx =>
      ((hF x (by linarith [hx.1]) hx.2).restrictScalars (𝕜 := ℝ)).comp (h_step_hyp_10040 x)
    have h2 : AnalyticOnNhd ℝ (fun x : ℝ => integrableMeasurableIntegralDef g x) (Ioo σs σ₂) := fun x hx =>
      ((h_mem_hyp_2302 (x : ℂ) (by simpa using hx.1)).restrictScalars (𝕜 := ℝ)).comp (h_step_hyp_10040 x)
    have hx₀ : (σ₁ + σ₂) / 2 ∈ Ioo σs σ₂ := ⟨by linarith, by linarith⟩
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun x : ℝ => F x) =ᶠ[𝓝 ((σ₁ + σ₂) / 2)] (fun x : ℝ => integrableMeasurableIntegralDef g x) := by
      filter_upwards [Ioo_mem_nhds (show σ₁ < (σ₁ + σ₂) / 2 by linarith)
        (show (σ₁ + σ₂) / 2 < σ₂ by linarith)] with x hx
      exact h_deriv_sum_hyp_4 x hx.1 hx.2
    intro x hx hx'
    exact h1.eqOn_of_preconnected_of_eventuallyEq h2 isPreconnected_Ioo hx₀ matrix_linear_eq_of_mvpoly_poly_lem_12 ⟨hx, hx'⟩
  obtain ⟨η₁, hη₁, h_step_hyp_55222⟩ := (hF σs (by linarith) h_lt_hyp_1998).exists_ball_analyticOnNhd
  set η : ℝ := min η₁ (σ₂ - σs) with h_step_hyp_5492
  have hη : 0 < η := lt_min hη₁ (by linarith)
  have h_analytic_hyp_16 : AnalyticOnNhd ℂ F (Metric.ball (σs : ℂ) η) :=
    h_step_hyp_55222.mono (Metric.ball_subset_ball (min_le_left _ _))
  have h_le_hyp_14686 : η ≤ σ₂ - σs := min_le_right _ _
  set a : ℝ := σs + η / 4 with h_step_hyp_7092
  set r : ℝ := 3 * η / 8 with h_step_hyp_7974
  have ha : σs < a := by rw [h_step_hyp_7092]; linarith
  have hr : 0 < r := by rw [h_step_hyp_7974]; positivity
  have h_lt_hyp_886 : a < σ₂ := by rw [h_step_hyp_7092]; linarith
  have hFa : AnalyticAt ℂ F (a : ℂ) := hF a (by linarith) h_lt_hyp_886
  have h_le_hyp_5712 : AnalyticAt ℂ (integrableMeasurableIntegralDef g) (a : ℂ) := h_mem_hyp_2302 (a : ℂ) (by simpa using ha)
  have h_step_hyp_44952 : F =ᶠ[𝓝 (a : ℂ)] integrableMeasurableIntegralDef g := by
    refine (hFa.frequently_eq_iff_eventually_eq h_le_hyp_5712).1 ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx =>
          Set.mem_compl_singleton_iff.2
            (Complex.ofReal_injective.ne (ne_of_gt (show a < x from hx))))
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [Ioo_mem_nhdsGT h_lt_hyp_886] with x hx
    exact h_eq_hyp_6764 x (lt_trans ha hx.1) hx.2
  have h_step_hyp_20886 : Metric.ball (a : ℂ) (η / 2) ⊆ Metric.ball (σs : ℂ) η := by
    apply Metric.ball_subset_ball'
    have hd : dist (a : ℂ) (σs : ℂ) = η / 4 := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      rw [h_step_hyp_7092]
      ring
    rw [hd]
    linarith
  have hdiff : DifferentiableOn ℂ F (Metric.ball (a : ℂ) (η / 2)) :=
    (h_analytic_hyp_16.mono h_step_hyp_20886).differentiableOn
  have hz : ((a - r : ℝ) : ℂ) ∈ Metric.ball (a : ℂ) (η / 2) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show a - r - a = -r by ring, abs_neg, abs_of_pos hr, h_step_hyp_7974]
    linarith
  have hT := Complex.hasSum_taylorSeries_on_ball hdiff hz
  have h_step_hyp_18558 : ∀ n : ℕ, ∀ τ : ℝ, σs < τ → IntegrableOn
      (fun t : ℝ => ((-(t : ℂ)) ^ n * g t) * Complex.exp (-(τ : ℂ) * t)) (Ioi 0) := by
    intro n
    induction n with
    | zero => intro τ hτ; simpa using hgint τ hτ
    | succ n ih =>
      intro τ hτ
      exact IntegrableOn.congr_fun (integrable_lt_lem ih τ hτ) (fun t _ => by ring)
        measurableSet_Ioi
  have h_step_hyp_57174 : ∀ n : ℕ, IntegrableOn (fun t : ℝ => t ^ n * (f t * rexp (-a * t))) (Ioi 0) := by
    intro n
    refine Integrable.mono (h_step_hyp_18558 n a ha)
      ((by fun_prop : Continuous fun t : ℝ => t ^ n).aestronglyMeasurable.mul
        (hgt a ha).aestronglyMeasurable) (ae_of_all _ fun t => le_of_eq ?_)
    simp [h_step_hyp_44526, norm_mul, norm_pow, Complex.norm_exp]
    ring
  have h_step_hyp_55316 : ∀ u : ℝ → ℝ,
      (((∫ t in Ioi (0 : ℝ), u t) : ℝ) : ℂ) = ∫ t in Ioi (0 : ℝ), ((u t : ℝ) : ℂ) :=
    fun u => integral_ofReal.symm
  have h_abs_hyp_36 : ∀ n : ℕ, (n ! : ℂ)⁻¹ • (((a - r : ℝ) : ℂ) - (a : ℂ)) ^ n •
      iteratedDeriv n F (a : ℂ) =
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ) := by
    intro n
    rw [h_step_hyp_44952.iteratedDeriv_eq n, integrable_lt_lem_6 n hgint (by simpa using ha), integrableMeasurableIntegralDef,
      smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul, h_step_hyp_55316]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [h_step_hyp_44526]
    push_cast
    rw [← convex_measure_eq_lem_4732 (r : ℂ) (t : ℂ) n]
    ring
  have h_sum_hyp_202 : HasSum (fun n : ℕ =>
      (((∫ t in Ioi (0 : ℝ), (r * t) ^ n / (n ! : ℝ) * (f t * rexp (-a * t))) : ℝ) : ℂ))
      (F ((a - r : ℝ) : ℂ)) := by
    convert hT using 1
    funext n
    exact (h_abs_hyp_36 n).symm
  have h_mem_hyp_4324 := Complex.summable_ofReal.1 h_sum_hyp_202.summable
  have hint' : a - r ∈ S := integrable_eq_of_integral_lem_2 hr.le (le_max_right t₀ 0)
    (fun t ht => hpos t (le_trans (le_max_left _ _) ht.le)) h_step_hyp_57174 h_mem_hyp_4324
  have hle := csInf_le hbdd hint'
  rw [← h_step_hyp_5562, h_step_hyp_7092, h_step_hyp_7974] at hle
  linarith

end AnalyticZeroFree
