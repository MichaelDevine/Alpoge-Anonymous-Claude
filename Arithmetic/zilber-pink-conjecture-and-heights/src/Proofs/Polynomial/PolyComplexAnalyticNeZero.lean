import Mathlib
import Proofs.Polynomial.PolyComplexDerivEq2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P.AuxNs1651

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem complex_norm_ne_zero_lem_9 {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem aux_sym_6565 {h_step_16186 : ℝ} (hρ : 0 < h_step_16186) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (h_step_16186 * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((h_step_16186 : ℂ) * aux_sym_2758 u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, aux_sym_9897⟩ := complex_norm_ne_zero_lem_9 ht hM (by positivity) htc
  have h_step_43467 : (h_step_16186 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / h_step_16186 ≠ 0 := div_ne_zero hs0 h_step_43467
  obtain ⟨u, hu, h_step_10447, h_step_36103, aux_sym_6739⟩ := complex_norm_le_lem_30 hq
  refine ⟨u, ?_, h_step_10447, h_step_36103, ?_⟩
  · rw [hu, mul_div_cancel₀ _ h_step_43467, hs]
  · rw [aux_sym_6739]
    have h1 : ‖s / h_step_16186‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact aux_sym_9897
    have h2 : Real.log ‖s / h_step_16186‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem complex_norm_le_lem_122 {h_step_16186 : ℝ} (h0 : 0 < h_step_16186) (h1 : h_step_16186 ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((h_step_16186 : ℂ) * q) ^ M‖ ≤ h_step_16186 := by
  have hn : ‖(h_step_16186 : ℂ) * q‖ ≤ h_step_16186 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc h_step_16186 * ‖q‖ ≤ h_step_16186 * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = h_step_16186 := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem complex_analytic_lem_61 {z0 : ℂ} (h_step_18726 : z0 ∈ AuxNs14) : AnalyticAt ℂ (fun t => aux_sym_5590 (z0 + t)) 0 := by
  have h : AnalyticAt ℂ aux_sym_5590 (z0 + 0) := by
    rw [add_zero]
    exact aux_sym_1422.J.aux_lem_6848.1.1.analyticAt (aux_sym_1422.A.AuxNs4138.aux_lem_25555.mem_nhds h_step_18726)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem dist_subset_of_complex_lem {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ AuxNs14 := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem of_complex_lem_210 {z0 : ℂ} (h_step_18726 : z0 ∈ AuxNs14) :
    aux_sym_3402 (AuxNs4916.complexAnalyticDef_4 (fun t => aux_sym_5590 (z0 + t)) (complex_analytic_lem_61 h_step_18726)) 1 := by
  intro p hp aux_sym_398
  have hfA := AuxNs4916.nhds_of_complex_analytic_lem_3 (fun t => aux_sym_5590 (z0 + t)) (complex_analytic_lem_61 h_step_18726)
  have hf1 : aux_sym_262 (1 : AuxStruct4) =ᶠ[𝓝 0] 1 := nhds_of_complex_lem_13 _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (aux_sym_5590 (z0 + t)) = 0 := by
    filter_upwards [aux_sym_398, hfA, hf1] with t h1 h2 h3
    have h2' : aux_sym_262 (AuxNs4916.complexAnalyticDef_4 (fun t => aux_sym_5590 (z0 + t)) (complex_analytic_lem_61 h_step_18726)) t =
      aux_sym_5590 (z0 + t) := h2
    have h_step_54981 : aux_sym_262 (1 : AuxStruct4) t = 1 := h3
    rw [h2', h_step_54981] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε h_step_18726
  refine of_complex_lem_266 aux_sym_1422.J.aux_lem_6848 isOpen_ball (dist_subset_of_complex_lem (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem eq_of_complex_lem_213 (w : ℂ) : aux_sym_1354 1 w = w := by simp [aux_sym_1354]

theorem aux_lem_30648 (h_step_7660 : auxDef_10666) : aux_decl_683 := by
  classical
  intro n V i hi z0 h_step_18726
  have hJ1 := aux_sym_1422.J.aux_lem_6848
  set A := AuxNs4916.complexAnalyticDef_4 (fun t => aux_sym_5590 (z0 + t)) (complex_analytic_lem_61 h_step_18726) with h_step_53407
  obtain ⟨M, h_step_13202, -, h_step_20283⟩ := aux_sym_216 h_step_7660 V i hi A 1 (of_complex_lem_210 h_step_18726)
  have aux_sym_7333 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := AuxNs4916.nhds_of_complex_analytic_lem_3 (fun t => aux_sym_5590 (z0 + t)) (complex_analytic_lem_61 h_step_18726)
  have hf1 : aux_sym_262 (1 : AuxStruct4) =ᶠ[𝓝 0] 1 := nhds_of_complex_lem_13 _ _ rfl
  obtain ⟨h_step_49238, aux_sym_3785, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨aux_sym_10151, -, h_step_33477⟩ := exp_lem_42 (lt_min one_pos (half_pos h_step_18726))
  set aux_sym_2778 := max h_step_13202 aux_sym_10151 with h_step_21946
  set h_step_16186 := Real.exp (-2 * Real.pi * aux_sym_2778) with h_step_9817
  have h_step_36804 : h_step_16186 < min 1 (z0.im / 2) := h_step_33477 aux_sym_2778 (le_max_right _ _)
  have h_step_22640 : 0 < h_step_16186 := Real.exp_pos _
  have h_step_38135 : h_step_16186 ≤ 1 := (lt_of_lt_of_le h_step_36804 (min_le_left _ _)).le
  have h_step_37232 : h_step_16186 < z0.im / 2 := lt_of_lt_of_le h_step_36804 (min_le_right _ _)
  set h_step_45438 : ℂ → ℂ := fun q => z0 + ((h_step_16186 : ℂ) * q) ^ (M : ℕ) with h_step_32295
  have h_step_20666 : DifferentiableOn ℂ h_step_45438 (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have aux_sym_4595 : ∀ q ∈ ball (0 : ℂ) 1, ‖((h_step_16186 : ℂ) * q) ^ (M : ℕ)‖ ≤ h_step_16186 := fun q hq =>
    complex_norm_le_lem_122 h_step_22640 h_step_38135 aux_sym_7333 (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨aux_sym_5487, h_step_48839, h_step_45365⟩ := h_step_20283 aux_sym_2778 (le_max_left _ _) 0 h_step_45438 h_step_20666
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [aux_sym_4595 q hq])⟩
    ⟨z0.im / 2, half_pos h_step_18726, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((h_step_16186 : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((h_step_16186 : ℂ) * q) ^ (M : ℕ)).im
      simp only [h_step_32295, Complex.add_im]
      linarith [aux_sym_4595 q hq]⟩
  obtain ⟨aux_sym_9424, h_step_39829⟩ := complex_le_of_mvpoly_finset_lem hJ1 aux_sym_5487 V.G
  set aux_sym_990 := max aux_sym_9424 1 with h_step_23437
  set ρ := min h_step_49238 ((h_step_16186 * Real.exp (-2 * Real.pi * aux_sym_990)) ^ (M : ℕ)) with h_step_44124
  have h_step_4685 : 0 < ρ := lt_min aux_sym_3785 (by positivity)
  have h_step_6880 : ρ ≤ (h_step_16186 * Real.exp (-2 * Real.pi * aux_sym_990)) ^ (M : ℕ) := min_le_right _ _
  have h_step_11827 : ∀ β ∈ aux_sym_5487, ∀ u : ℂ, β.β u i = z0 + ((h_step_16186 : ℂ) * aux_sym_2758 u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := h_step_48839 β hβ
    simp [AuxStruct203.β, he, hφ, h_step_32295]
  have h_step_17290 : ∀ β ∈ aux_sym_5487, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ AuxNs14, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, aux_sym_6739⟩ := aux_sym_6565 h_step_22640 aux_sym_7333 aux_sym_990 (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw h_step_6880)
    refine ⟨u, show 0 < u.im by linarith [le_max_right aux_sym_9424 1], ?_⟩
    rw [h_step_11827 β hβ u, hu]
    ring
  have aux_sym_3171 : ∀ β ∈ aux_sym_5487, ∀ u : ℂ, aux_sym_990 ≤ u.im → aux_sym_3524 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine aux_lem_6010 V β i (fun k hk => ?_) ?_ (h_step_39829 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := h_step_48839 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [AuxStruct203.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have h_step_54005 : U ⊆ AuxNs14 := fun w hw => dist_subset_of_complex_lem (r := ρ) (by
        have h1 : (h_step_16186 * Real.exp (-2 * Real.pi * aux_sym_990)) ^ (M : ℕ) ≤ h_step_16186 * Real.exp (-2 * Real.pi * aux_sym_990) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * aux_sym_990) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right aux_sym_9424 1]
            nlinarith) aux_sym_7333
        have h2 : h_step_16186 * Real.exp (-2 * Real.pi * aux_sym_990) ≤ h_step_16186 := by
          have : Real.exp (-2 * Real.pi * aux_sym_990) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right aux_sym_9424 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos h_step_4685)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (of_complex_lem_266 hJ1 hUo h_step_54005 hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, h_step_29485⟩ := h_step_17290 β hβ w hw0 hw1
      exact ⟨u, hu, h_step_29485⟩
  refine ⟨ρ, h_step_4685, ↑(aux_sym_5487.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => h_step_17290 β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV h_step_9372 hzi
  obtain ⟨u, hu, h_step_10447, h_step_36103, aux_sym_6739⟩ :=
    aux_sym_6565 h_step_22640 aux_sym_7333 aux_sym_990 (norm_pos_iff.mp h_step_9372) (lt_of_lt_of_le hzi h_step_6880)
  have h_step_1129 : u ∈ R := ⟨h_step_10447, h_step_36103, by linarith [le_max_right aux_sym_9424 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right aux_sym_9424 1]
  have hq : aux_sym_2758 (u + Complex.I * aux_sym_2778) ^ (M : ℕ) = z i - z0 := by rw [complex_exp_eq_lem_25, ← h_step_9817, hu]
  have ht : dist (z i - z0) 0 < h_step_49238 := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have h_step_50050 : aux_sym_262 A (z i - z0) = aux_sym_5590 (z0 + (z i - z0)) := hA1
  have h_step_46224 : aux_sym_262 (1 : AuxStruct4) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := h_step_45365 z hz hV u hu0 (by rw [hq, h_step_46224]; exact one_ne_zero)
    (by rw [hq, h_step_50050, h_step_46224, div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have aux_sym_6363 : z = aux_sym_47 γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [aux_sym_47, γ, dif_pos rfl, eq_of_complex_lem_213]
      rw [h_step_11827 β hβ u, hu]
      ring
    · simp only [aux_sym_47, γ, dif_neg hk]
      exact hg' k hk
  have h_step_52612 : aux_sym_3524 (β.β u) ∈ V.V := by
    rw [← eq_of_complex_lem_811 hJ1 γ (fun k => mem_of_complex_lem_175 β hu0 k), ← aux_sym_6363]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, aux_sym_3171 β hβ u aux_sym_6739.le h_step_52612⟩, u, h_step_1129, γ, by simp [γ], aux_sym_6363⟩

end

end aux_sym_1422.P.AuxNs1651
