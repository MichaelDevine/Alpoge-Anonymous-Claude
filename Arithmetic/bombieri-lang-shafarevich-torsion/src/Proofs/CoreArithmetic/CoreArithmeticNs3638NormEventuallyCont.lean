import Mathlib

open Filter Topology Metric

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638

private lemma norm_eventually_of_cont_closed_lem {X ι κ : Type} [MetricSpace X] [Fintype ι] [Fintype κ]
    {S : Set (ι ⊕ κ → ℂ)} (hS : IsClosed S) (smul : ∀ v ∈ S, ∀ c : ℂ, c • v ∈ S) {G : X → ι → ℂ}
    (hG : Continuous G) {W : X → κ → ℂ} (mem : ∀ x, Sum.elim (G x) (W x) ∈ S)
    (zero : ∀ v ∈ S, (∀ i, v (.inl i) = 0) → v = 0) (x : X) :
    ∃ R, ∀ᶠ y in 𝓝 x, ‖W y‖ ≤ R := by
  by_contra! h
  have hy : ∀ m : ℕ, ∃ y, dist y x < 1 / ((m : ℝ) + 1) ∧ (m : ℝ) + 1 < ‖W y‖ := fun m =>
    ((h ((m : ℝ) + 1)).and_eventually (ball_mem_nhds x (by positivity))).exists.imp
      fun y hy => ⟨hy.2, hy.1⟩
  choose y hyx h_step_hyp_4652 using hy
  have polynomial_rings_le_lem_1006 : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => (hyx m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hN1 : ∀ m, 1 ≤ ‖W (y m)‖ := fun m => by
    have := h_step_hyp_4652 m
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have h_tendsto_hyp_50 : Tendsto (fun m => ‖W (y m)‖) atTop atTop :=
    tendsto_atTop_mono (fun m => (h_step_hyp_4652 m).le)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  set c : ℕ → ℂ := fun m => ((‖W (y m)‖⁻¹ : ℝ) : ℂ) with hc
  have core_arithmetic_mem_lem_832 : ∀ m, ‖c m‖ = ‖W (y m)‖⁻¹ := fun m => by
    simp only [hc, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))
  have hc0 : Tendsto c atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp h_tendsto_hyp_50.inv_tendsto_atTop
    rw [Complex.ofReal_zero] at this
    exact this
  set v : ℕ → ι ⊕ κ → ℂ := fun m => c m • Sum.elim (G (y m)) (W (y m)) with core_arithmetic_eq_lem_15176
  have h_mem_hyp_2832 : ∀ m, v m ∈ S := fun m => smul _ (mem _) _
  have h_tendsto_hyp_40 : Tendsto (fun m => G (y m)) atTop (𝓝 (G x)) := (hG.tendsto x).comp polynomial_rings_le_lem_1006
  have hvb : ∀ᶠ m in atTop, v m ∈ closedBall (0 : ι ⊕ κ → ℂ) (‖G x‖ + 1) := by
    filter_upwards [h_tendsto_hyp_40.norm.eventually (gt_mem_nhds (lt_add_one ‖G x‖))] with m hm
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    have hinv : ‖W (y m)‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hN1 m)
    rintro (i | k)
    · simp only [core_arithmetic_eq_lem_15176, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, norm_mul, core_arithmetic_mem_lem_832]
      calc ‖W (y m)‖⁻¹ * ‖G (y m) i‖ ≤ 1 * ‖G (y m)‖ :=
            mul_le_mul hinv (norm_le_pi_norm _ i) (norm_nonneg _) zero_le_one
        _ ≤ ‖G x‖ + 1 := by linarith
    · simp only [core_arithmetic_eq_lem_15176, Pi.smul_apply, Sum.elim_inr, smul_eq_mul, norm_mul, core_arithmetic_mem_lem_832]
      calc ‖W (y m)‖⁻¹ * ‖W (y m) k‖ ≤ ‖W (y m)‖⁻¹ * ‖W (y m)‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm _ k) (inv_nonneg.2 (norm_nonneg _))
        _ = 1 := inv_mul_cancel₀ (by linarith [hN1 m])
        _ ≤ ‖G x‖ + 1 := by linarith [norm_nonneg (G x)]
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hvb.frequently
  have haS : a ∈ S := hS.mem_of_tendsto ha (Eventually.of_forall fun n => h_mem_hyp_2832 _)
  have ha0 : a = 0 := by
    refine zero a haS fun i => ?_
    have h1 : Tendsto (fun n => v (φ n) (.inl i)) atTop (𝓝 (a (.inl i))) :=
      ((continuous_apply _).tendsto _).comp ha
    have h2 : Tendsto (fun m => v m (.inl i)) atTop (𝓝 0) := by
      have := hc0.mul (((continuous_apply i).tendsto _).comp h_tendsto_hyp_40)
      simpa [core_arithmetic_eq_lem_15176] using this
    exact tendsto_nhds_unique h1 (h2.comp hφ.tendsto_atTop)
  have hψ : Continuous fun w : ι ⊕ κ → ℂ => ‖fun k => w (.inr k)‖ :=
    continuous_norm.comp (continuous_pi fun k => continuous_apply _)
  have h_step_hyp_34334 : ∀ m, ‖fun k => v m (.inr k)‖ = 1 := fun m => by
    have : (fun k => v m (.inr k)) = c m • W (y m) := by
      funext k
      simp [core_arithmetic_eq_lem_15176]
    rw [this, norm_smul, core_arithmetic_mem_lem_832, inv_mul_cancel₀ (by linarith [hN1 m])]
  have h3 : Tendsto (fun n => ‖fun k => v (φ n) (.inr k)‖) atTop (𝓝 ‖fun k => a (.inr k)‖) :=
    (hψ.tendsto a).comp ha
  have h4 : ‖fun k => a (.inr k)‖ = 1 :=
    tendsto_nhds_unique h3 (by simp only [h_step_hyp_34334]; exact tendsto_const_nhds)
  rw [ha0] at h4
  simp only [Pi.zero_apply] at h4
  rw [← Pi.zero_def, norm_zero] at h4
  exact zero_ne_one h4

theorem cont_prop_of_closed_lem_2 {X ι κ : Type} [MetricSpace X] [Fintype ι] [Fintype κ] {S : Set (ι ⊕ κ → ℂ)}
    (hS : IsClosed S) (smul : ∀ v ∈ S, ∀ c : ℂ, c • v ∈ S) {G : X → ι → ℂ} (hG : Continuous G) {W : X → κ → ℂ}
    (mem : ∀ x, Sum.elim (G x) (W x) ∈ S) (zero : ∀ v ∈ S, (∀ i, v (.inl i) = 0) → v = 0)
    (uniq : ∀ x v, Sum.elim (G x) v ∈ S → v = W x) : Continuous W := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨R, hR⟩ := norm_eventually_of_cont_closed_lem hS smul hG mem zero x
  refine tendsto_of_subseq_tendsto fun deriv_norm_integral_le_lem hns => ?_
  have hfr : ∃ᶠ n in atTop, W (deriv_norm_integral_le_lem n) ∈ closedBall (0 : κ → ℂ) R :=
    ((hns.eventually hR).mono fun n hn => mem_closedBall_zero_iff.2 hn).frequently
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hfr
  refine ⟨φ, ?_⟩
  have hx : Tendsto (fun n => deriv_norm_integral_le_lem (φ n)) atTop (𝓝 x) := hns.comp hφ.tendsto_atTop
  have hlim : Tendsto (fun n => Sum.elim (G (deriv_norm_integral_le_lem (φ n))) (W (deriv_norm_integral_le_lem (φ n)))) atTop
      (𝓝 (Sum.elim (G x) a)) := by
    rw [tendsto_pi_nhds]
    rintro (i | k)
    · exact ((continuous_apply i).tendsto _).comp ((hG.tendsto x).comp hx)
    · exact ((continuous_apply k).tendsto _).comp ha
  have hax : a = W x := uniq x a (hS.mem_of_tendsto hlim (Eventually.of_forall fun n => mem _))
  rw [← hax]
  exact ha

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638
