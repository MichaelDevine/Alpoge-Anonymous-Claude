module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1830

theorem integrable_integral_le_of_tendsto_lem {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c : ℝ} (hf : ∀ n, Integrable (f n) μ)
    (h₀ : ∀ n x, 0 ≤ f n x) (lim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hc : ∀ᶠ n in atTop, ∫ x, f n x ∂μ ≤ c) : Integrable g μ ∧ ∫ x, g x ∂μ ≤ c := by
  have g₀ : ∀ x, 0 ≤ g x := fun x => ge_of_tendsto' (lim x) fun n => h₀ n x
  have c₀ : 0 ≤ c := by
    obtain ⟨n, hn⟩ := hc.exists
    exact (integral_nonneg (h₀ n)).trans hn
  have bound : liminf (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop ≤ ENNReal.ofReal c := by
    refine liminf_le_of_frequently_le (hc.mono fun n hn => ?_).frequently
    simp only [Real.enorm_eq_ofReal (h₀ n _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hf n) (ae_of_all _ (h₀ n))]
    exact ENNReal.ofReal_le_ofReal hn
  have int : Integrable g μ := integrable_of_tendsto (ae_of_all _ lim) (fun n => (hf n).aestronglyMeasurable)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound)
  refine ⟨int, (ENNReal.ofReal_le_ofReal_iff c₀).1 ?_⟩
  have integral_le_of_cont_measurable_lem := lintegral_enorm_le_liminf_of_tendsto (ae_of_all μ lim) fun n => (hf n).aestronglyMeasurable.enorm
  simp only [Real.enorm_eq_ofReal (g₀ _)] at integral_le_of_cont_measurable_lem
  rw [ofReal_integral_eq_lintegral_ofReal int (ae_of_all _ g₀)]
  exact integral_le_of_cont_measurable_lem.trans bound

theorem tendsto_eq_of_integrable_lem {e : ℝ → ℝ} (anti : Antitone e) (h₀ : ∀ x, 0 ≤ e x) (int : IntegrableOn e (Ioi 0)) :
    Tendsto (fun b => b * e b) atTop (𝓝 0) := by
  have tail : Tendsto (fun b : ℝ => 2 * ∫ x in Ioi (b / 2), e x) atTop (𝓝 0) := by
    simpa using (tendsto_integral_Ioi_zero (f := e) (μ := volume) (tendsto_id.atTop_div_const two_pos)).const_mul 2
  refine squeeze_zero' ((eventually_ge_atTop 0).mono fun b hb => mul_nonneg hb (h₀ b))
    ((eventually_ge_atTop 0).mono fun b hb => ?_) tail
  have convex_measure_eq_lem_2568 : IntegrableOn e (Ioi (b / 2)) := int.mono_set (Ioi_subset_Ioi (by linarith))
  have h₁ : ∫ _ in Ioc (b / 2) b, e b ≤ ∫ x in Ioc (b / 2) b, e x :=
    setIntegral_mono_on (integrableOn_const (by simp)) (convex_measure_eq_lem_2568.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      fun x hx => anti hx.2
  have h₂ : ∫ x in Ioc (b / 2) b, e x ≤ ∫ x in Ioi (b / 2), e x :=
    setIntegral_mono_set convex_measure_eq_lem_2568 (ae_of_all _ h₀) Ioc_subset_Ioi_self.eventuallyLE
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul] at h₁
  linarith

theorem tendsto_integral_eq_of_integrable_lem_2 {e : ℝ → ℝ} (anti : Antitone e) (h₀ : ∀ x, 0 ≤ e x)
    (int : IntegrableOn e (Ioi 0)) :
    Tendsto (fun b => (∫ x in (0:ℝ)..b, e x) - b * e b) atTop (𝓝 (∫ x in Ioi 0, e x)) := by
  simpa using (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_id).sub (tendsto_eq_of_integrable_lem anti h₀ int)

section CoreArithmeticNs2422
variable {G g : ℝ → ℝ}

private theorem integral_le_of_convex_lem (hG : ∀ x, HasDerivAt G (g x) x) (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ ξ ∈ Icc (x - t) x, G x - G (x - t) = t * g ξ := by
  rcases ht.eq_or_lt with rfl | pos
  · exact ⟨x, by simp, by simp⟩
  obtain ⟨ξ, mem, hξ⟩ := exists_hasDerivAt_eq_slope G g (show x - t < x by linarith)
    (fun y _ => (hG y).continuousAt.continuousWithinAt) fun y _ => hG y
  refine ⟨ξ, Ioo_subset_Icc_self mem, ?_⟩
  rw [hξ, sub_sub_cancel, mul_div_cancel₀ _ pos.ne']

private theorem sum_exists_of_has_deriv_lem (hG : ∀ x, HasDerivAt G (g x) x) (a : ℝ) {δ τ : ℝ} (hδ : 0 < δ) (hτ : τ ∈ Icc (0:ℝ) 1)
    (k : ℕ) : ∃ θ ∈ Icc 0 δ, ∃ ξ ∈ Icc a (a + δ), ∃ ζ ∈ Icc (a + k * δ) (a + k * δ + δ),
      ∑ j ∈ Finset.range k, (g (a + θ + (j + 1) * δ) - g (a + θ + (j + 1) * δ - τ * δ)) = τ * (g ζ - g ξ) := by
  have t₀ : 0 ≤ τ * δ := mul_nonneg hτ.1 hδ.le
  have t₁ : τ * δ ≤ δ := mul_le_of_le_one_left hδ.le hτ.2
  let D : ℝ → ℝ := fun x => G x - G (x - τ * δ)
  have hD : ∀ x, HasDerivAt D (g x - g (x - τ * δ)) x := fun x => (hG x).sub ((hG _).comp_sub_const x _)
  have hΦ : ∀ θ, HasDerivAt (fun θ => ∑ j ∈ Finset.range k, D (a + θ + (j + 1) * δ))
      (∑ j ∈ Finset.range k, (g (a + θ + (j + 1) * δ) - g (a + θ + (j + 1) * δ - τ * δ))) θ := fun θ =>
    HasDerivAt.fun_sum fun j _ => ((hD _).comp_add_const _ _).comp_const_add a θ
  obtain ⟨θ, mem, hθ⟩ := integral_le_of_convex_lem hΦ δ hδ.le
  obtain ⟨ξ, h_mem_hyp_3558, hξ⟩ := integral_le_of_convex_lem hG (a + δ) t₀
  obtain ⟨ζ, h_step_hyp_5804, hζ⟩ := integral_le_of_convex_lem hG (a + k * δ + δ) t₀
  refine ⟨θ, by simpa using mem, ξ, ⟨by linarith [h_mem_hyp_3558.1], h_mem_hyp_3558.2⟩, ζ, ⟨by linarith [h_step_hyp_5804.1], h_step_hyp_5804.2⟩, ?_⟩
  have matrix_linear_mem_lem_122 := Finset.sum_range_sub (fun j : ℕ => D (a + j * δ + δ)) k
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (g := fun j : ℕ => D (a + (j + 1 : ℕ) * δ + δ) - D (a + j * δ + δ))
    fun j _ => by congr 2 <;> push_cast <;> ring, matrix_linear_mem_lem_122] at hθ
  simp only [D, Nat.cast_zero, zero_mul, add_zero, hξ, hζ] at hθ
  exact mul_left_cancel₀ hδ.ne' (by linarith)

theorem sum_exists_of_cont_lem {f : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {a b τ ε : ℝ} (hab : a < b)
    (hτ : τ ∈ Icc (0:ℝ) 1) (hε : 0 < ε) : ∃ (a' δ : ℝ) (k : ℕ), 0 < δ ∧ δ ≤ ε ∧ a' ≤ a + ε ∧ b ≤ a' + k * δ ∧
      f a' + ∑ j ∈ Finset.range k, (g (a' + (j + 1) * δ) - g (a' + (j + 1) * δ - τ * δ)) ≤
        f a + τ * (g b - g a) + ε := by
  have matrix_det_eq_lem_112 : 0 < ε / 3 := by positivity
  obtain ⟨η₁, pos₁, h₁⟩ := Metric.continuousAt_iff.1 (hf.continuousAt (x := a)) _ matrix_det_eq_lem_112
  obtain ⟨η₂, pos₂, h₂⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := a)) _ matrix_det_eq_lem_112
  obtain ⟨η₃, h_step_hyp_12590, h₃⟩ := Metric.continuousAt_iff.1 (hg.continuousAt (x := b)) _ matrix_det_eq_lem_112
  have lim : Tendsto (fun k : ℕ => (b - a) / k) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨k, k₀, k₁, k₂, k₃, k₄⟩ := ((eventually_gt_atTop 0).and ((lim.eventually_lt_const pos₁).and
    ((lim.eventually_lt_const pos₂).and ((lim.eventually_lt_const h_step_hyp_12590).and (lim.eventually_lt_const hε))))).exists
  have kpos : (0:ℝ) < k := Nat.cast_pos.2 k₀
  set δ := (b - a) / k with hδ
  have δpos : 0 < δ := div_pos (sub_pos.2 hab) kpos
  have coreArithmeticDef_324 : a + k * δ = b := by rw [hδ, mul_div_cancel₀ _ kpos.ne']; ring
  obtain ⟨θ, mem, ξ, h_mem_hyp_3558, ζ, h_step_hyp_5804, sum⟩ :=
    sum_exists_of_has_deriv_lem (fun x => (hg.integral_hasStrictDerivAt 0 x).hasDerivAt) a δpos hτ k
  rw [coreArithmeticDef_324] at h_step_hyp_5804
  have sum_ne_zero_of_abs_lem : ∀ {x y η : ℝ}, x ∈ Icc y (y + δ) → δ < η → dist x y < η := fun h h' => by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h.1, h.2]
  have e₁ := abs_lt.1 (h₁ (sum_ne_zero_of_abs_lem (x := a + θ) ⟨by linarith [mem.1], by linarith [mem.2]⟩ k₁))
  have e₂ := abs_lt.1 (h₂ (sum_ne_zero_of_abs_lem h_mem_hyp_3558 k₂))
  have e₃ := abs_lt.1 (h₃ (sum_ne_zero_of_abs_lem h_step_hyp_5804 k₃))
  refine ⟨a + θ, δ, k, δpos, k₄.le, by linarith [mem.2], by linarith [mem.1], ?_⟩
  rw [sum]
  nlinarith [mul_le_mul_of_nonneg_left (show g ζ - g ξ ≤ g b - g a + 2 * ε / 3 by linarith [e₂.1, e₃.2]) hτ.1,
    mul_le_of_le_one_left hε.le hτ.2, e₁.2]
end CoreArithmeticNs2422

theorem abs_exists_lem_10 {a δ t : ℝ} {k : ℕ} (hδ : 0 < δ) (h₁ : a ≤ t) (h₂ : t ≤ a + k * δ) :
    ∃ j ≤ k, |t - (a + j * δ)| ≤ δ := by
  have nonneg : 0 ≤ (t - a) / δ := div_nonneg (sub_nonneg.2 h₁) hδ.le
  refine ⟨⌊(t - a) / δ⌋₊, Nat.floor_le_of_le ((div_le_iff₀ hδ).2 (by linarith)), ?_⟩
  have l := (le_div_iff₀ hδ).1 (Nat.floor_le nonneg)
  have u := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one ((t - a) / δ))
  rw [abs_le]; constructor <;> linarith

end PlacedTensorLiouville.ConvexMeasureNs1830
