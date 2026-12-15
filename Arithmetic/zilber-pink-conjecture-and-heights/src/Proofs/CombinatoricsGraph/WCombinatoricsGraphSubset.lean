import Mathlib
import Proofs.ArtinGalois.WInt

set_option autoImplicit false

namespace PureShimura.W

open Metric Complex


theorem combinatorics_graph_subset_of_diff_on_diff_lem (H : ℂ → ℂ) (t A : ℝ) (ht : 0 < t) (hA : 0 < A)
    (hd : DifferentiableOn ℂ H (ball 0 t)) (h0 : H 0 = 0) (hA' : ‖deriv H 0‖ = A)
    (hb : ∀ u ∈ ball (0:ℂ) t, ‖H u‖ ≤ 2 * A * t) :
    ball (0:ℂ) (A * t / 40) ⊆ H '' ball 0 t := by
  obtain ⟨a, ha⟩ : ∃ a, a = deriv H 0 := ⟨_, rfl⟩
  have h_has_deriv_hyp_6 : HasDerivAt H a 0 := ha ▸ (hd.differentiableAt (ball_mem_nhds 0 ht)).hasDerivAt
  obtain ⟨K, hK⟩ : ∃ K : ℂ → ℂ, K = fun u => H u - a * u := ⟨_, rfl⟩
  have h_step_hyp_15468 : DifferentiableOn ℂ K (ball 0 t) := hK ▸ hd.sub (by fun_prop)
  have hK0 : K 0 = 0 := by simp [hK, h0]
  have h_deriv_hyp_12 : deriv K 0 = 0 := by
    have : HasDerivAt K (a - a * 1) 0 := hK ▸ h_has_deriv_hyp_6.sub ((hasDerivAt_id (0:ℂ)).const_mul a)
    rw [this.deriv]; ring
  have h_le_hyp_9416 : ∀ u ∈ ball (0:ℂ) t, ‖K u‖ ≤ 3 * A * t := by
    intro u hu
    have hu' : ‖u‖ < t := mem_ball_zero_iff.mp hu
    have h1 : ‖a * u‖ ≤ A * t := by
      rw [norm_mul, ha, hA']; exact mul_le_mul_of_nonneg_left hu'.le hA.le
    have h2 : ‖K u‖ ≤ ‖H u‖ + ‖a * u‖ := by rw [hK]; exact norm_sub_le _ _
    linarith [hb u hu]
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = dslope K 0 := ⟨_, rfl⟩
  have h_eq_hyp_7670 : DifferentiableOn ℂ G (ball 0 t) :=
    hG ▸ (Complex.differentiableOn_dslope (ball_mem_nhds 0 ht)).mpr h_step_hyp_15468
  have h_ne_zero_hyp_1506 : G 0 = 0 := by rw [hG, dslope_same, h_deriv_hyp_12]
  have h_eq_hyp_696 : ∀ u ∈ ball (0:ℂ) t, ‖G u‖ ≤ 3 * A := by
    intro u hu
    have := Complex.norm_dslope_le_div_of_mapsTo_ball h_step_hyp_15468 (R₂ := 3 * A * t) (fun v core_arithmetic_eq_lem_15176 => by
      rw [mem_closedBall, hK0, dist_zero_right]; exact h_le_hyp_9416 v core_arithmetic_eq_lem_15176) hu
    rw [hG]; calc _ ≤ 3 * A * t / t := this
      _ = 3 * A := by field_simp
  have val_fld_4718 : ∀ u ∈ ball (0:ℂ) t, ‖dslope G 0 u‖ ≤ 3 * A / t := fun u hu =>
    Complex.norm_dslope_le_div_of_mapsTo_ball h_eq_hyp_7670 (fun v core_arithmetic_eq_lem_15176 => by
      rw [mem_closedBall, h_ne_zero_hyp_1506, dist_zero_right]; exact h_eq_hyp_696 v core_arithmetic_eq_lem_15176) hu
  have hKu : ∀ u ∈ ball (0:ℂ) t, ‖K u‖ ≤ ‖u‖ ^ 2 * (3 * A / t) := by
    intro u hu
    have e1 := sub_smul_dslope K 0 u
    have e2 := sub_smul_dslope G 0 u
    rw [hK0, sub_zero, sub_zero, smul_eq_mul, ← hG] at e1
    rw [h_ne_zero_hyp_1506, sub_zero, sub_zero, smul_eq_mul] at e2
    rw [← e1, ← e2, norm_mul, norm_mul, pow_two, mul_assoc]
    gcongr
    exact val_fld_4718 u hu
  have h_step_hyp_52550 : ∀ u ∈ sphere (0:ℂ) (t / 10), A * t / 20 ≤ ‖H u - H 0‖ := by
    intro u hu
    have h_nat_deg_hyp_74 : ‖u‖ = t / 10 := by simpa using hu
    have combinatoricsGraphDef_132 : u ∈ ball (0:ℂ) t := mem_ball_zero_iff.mpr (by rw [h_nat_deg_hyp_74]; linarith)
    have hk := hKu u combinatoricsGraphDef_132
    rw [h_nat_deg_hyp_74] at hk
    have hsplit : H u - H 0 = a * u + K u := by rw [hK, h0]; ring
    have hau : ‖a * u‖ = A * (t / 10) := by rw [norm_mul, ha, hA', h_nat_deg_hyp_74]
    have h_eq_hyp_6180 : ‖a * u‖ ≤ ‖a * u + K u‖ + ‖K u‖ := by
      calc ‖a * u‖ = ‖(a * u + K u) - K u‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have hk' : (t / 10) ^ 2 * (3 * A / t) = 3 * A * t / 100 := by field_simp; ring
    rw [hsplit]
    nlinarith
  have hdc : DiffContOnCl ℂ H (ball (0:ℂ) (t / 10)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hd.mono (closedBall_subset_ball (by linarith))
  have ha0 : a ≠ 0 := by intro h; rw [← ha, h, norm_zero] at hA'; linarith
  have h_frequently_hyp : ∃ᶠ z in nhds (0:ℂ), H z ≠ H 0 :=
    ((h_has_deriv_hyp_6.eventually_ne ha0).frequently).filter_mono nhdsWithin_le_nhds
  have hball := hdc.ball_subset_image_closedBall (by positivity) h_step_hyp_52550 h_frequently_hyp
  rw [h0, show A * t / 20 / 2 = A * t / 40 by ring] at hball
  exact hball.trans (Set.image_mono (closedBall_subset_ball (by linarith)))

theorem deriv_norm_le_of_diff_on_diff_lem_2 (h : ℂ → ℂ) (r : ℝ) (hr : 0 < r) (hd : DifferentiableOn ℂ h (ball 0 r))
    (h0 : deriv h 0 ≠ 0) : ∃ z₁ : ℂ, ∃ t : ℝ, 0 < t ∧ ball z₁ t ⊆ ball 0 r ∧
      r / 2 * ‖deriv h 0‖ ≤ 2 * t * ‖deriv h z₁‖ ∧ ∀ z ∈ ball z₁ t, ‖deriv h z‖ ≤ 2 * ‖deriv h z₁‖ := by
  have hcont : ContinuousOn (deriv h) (ball 0 r) := (hd.deriv isOpen_ball).continuousOn
  have hsub : closedBall (0:ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hφ : ContinuousOn (fun z : ℂ => (r / 2 - ‖z‖) * ‖deriv h z‖) (closedBall 0 (r / 2)) :=
    (continuousOn_const.sub continuous_norm.continuousOn).mul (hcont.mono hsub).norm
  have h_mem_hyp_1634 : (0:ℂ) ∈ closedBall (0:ℂ) (r / 2) := mem_closedBall_self (by linarith)
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall (0:ℂ) (r / 2)).exists_isMaxOn ⟨0, h_mem_hyp_1634⟩ hφ
  have hle : (r / 2 - ‖(0:ℂ)‖) * ‖deriv h 0‖ ≤ (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ := hmax h_mem_hyp_1634
  rw [norm_zero, sub_zero] at hle
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr h0)
  have h_norm_lt_hyp_66 : ‖z₁‖ < r / 2 := by
    by_contra hc; push_neg at hc
    have : (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    linarith
  have hnorm : ∀ z ∈ ball z₁ ((r / 2 - ‖z₁‖) / 2), ‖z‖ < ‖z₁‖ + (r / 2 - ‖z₁‖) / 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖z₁ + (z - z₁)‖ := by ring_nf
      _ ≤ ‖z₁‖ + ‖z - z₁‖ := norm_add_le _ _
      _ < _ := by linarith
  refine ⟨z₁, (r / 2 - ‖z₁‖) / 2, by linarith, fun z hz => ?_, by linarith, fun z hz => ?_⟩
  · have := hnorm z hz
    exact mem_ball_zero_iff.mpr (by linarith)
  · have h_mem_hyp_3560 := hnorm z hz
    have h_norm_sum_le_hyp_2 : z ∈ closedBall (0:ℂ) (r / 2) := mem_closedBall_zero_iff.mpr (by linarith)
    have hm : (r / 2 - ‖z‖) * ‖deriv h z‖ ≤ (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ := hmax h_norm_sum_le_hyp_2
    have ht' : 0 < (r / 2 - ‖z₁‖) / 2 := by linarith
    have h3 : (r / 2 - ‖z₁‖) / 2 * ‖deriv h z‖ ≤ (r / 2 - ‖z‖) * ‖deriv h z‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    nlinarith

theorem combinatorics_graph_le_of_ncard_abs_lem (g h : ℂ → ℂ) (r ρ : ℝ) (n : ℕ) (w₀ : ℂ)
    (hg : ∀ z ∈ ball (0:ℂ) r, g z = g 0 * exp (h z))
    (h_step_hyp_26934 : ∀ v, {s ∈ ball (0 : ℂ) r | g s = v}.encard ≤ n)
    (h_step_hyp_6472 : ball w₀ ρ ⊆ h '' ball 0 r) : ρ ≤ 2 * Real.pi * n := by
  by_contra hc; push_neg at hc
  have matrix_linear_exists_lem_288 : ∀ k : Fin (n + 1), ∃ s ∈ ball (0:ℂ) r, h s = w₀ + 2 * Real.pi * I * ((k : ℕ) : ℂ) := by
    intro k
    apply h_step_hyp_6472
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hn : ‖(2 * Real.pi * I * ((k : ℕ) : ℂ) : ℂ)‖ = 2 * Real.pi * (k : ℕ) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [hn]
    have hk : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.2
    have := Real.pi_pos
    nlinarith
  choose s hs h_step_hyp_8682 using matrix_linear_exists_lem_288
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hinj : Function.Injective s := by
    intro k l artin_galois_exists_lem_838
    have e := congrArg h artin_galois_exists_lem_838
    rw [h_step_hyp_8682, h_step_hyp_8682] at e
    have e' : ((k : ℕ) : ℂ) = ((l : ℕ) : ℂ) := mul_left_cancel₀ h2 (add_left_cancel e)
    exact Fin.ext (by exact_mod_cast e')
  have hsub : ((Finset.univ.image s : Finset ℂ) : Set ℂ) ⊆ {z ∈ ball (0:ℂ) r | g z = g 0 * exp w₀} := by
    intro z hz
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    obtain ⟨k, rfl⟩ := hz
    refine ⟨hs k, ?_⟩
    rw [hg _ (hs k), h_step_hyp_8682, Complex.exp_add,
      show (2 * Real.pi * I * ((k : ℕ) : ℂ)) = ((k : ℕ) : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have := (Set.encard_le_encard hsub).trans (h_step_hyp_26934 (g 0 * exp w₀))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at this
  norm_cast at this
  omega

theorem has_deriv_deriv_mem_of_diff_on_diff_lem (g : ℂ → ℂ) (r : ℝ) (hg : DifferentiableOn ℂ g (ball 0 r))
    (coeff_ne_zero_of_val_lem : ∀ s ∈ ball (0:ℂ) r, g s ≠ 0) : ∃ h : ℂ → ℂ,
      (∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv g z / g z) z) ∧ ∀ z ∈ ball (0:ℂ) r, g z = g 0 * exp (h z) := by
  have hf : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 r) :=
    (hg.deriv isOpen_ball).div hg coeff_ne_zero_of_val_lem
  obtain ⟨h₁, hh₁⟩ := hf.isExactOn_ball
  refine ⟨fun z => h₁ z - h₁ 0, fun z hz => (hh₁ z hz).sub_const _, ?_⟩
  have hq : ∀ z ∈ ball (0:ℂ) r, HasDerivAt (fun z => g z * exp (-h₁ z)) 0 z := by
    intro z hz
    have h_ne_zero_hyp_186 : HasDerivAt g (deriv g z) z := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have he := ((hh₁ z hz).neg).cexp
    convert h_ne_zero_hyp_186.mul he using 1
    field_simp [coeff_ne_zero_of_val_lem z hz]; ring
  have hconst : ∀ z ∈ ball (0:ℂ) r, g z * exp (-h₁ z) = g 0 * exp (-h₁ 0) := by
    intro z hz
    have h0 : (0:ℂ) ∈ ball (0:ℂ) r := by
      have := mem_ball_zero_iff.mp hz; exact mem_ball_self (lt_of_le_of_lt (norm_nonneg _) this)
    have := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun x hx => (hq x hx).differentiableAt) (fun x hx => by rw [(hq x hx).deriv, norm_zero]) h0 hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  intro z hz
  have e := hconst z hz
  calc g z = g z * exp (-h₁ z) * exp (h₁ z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = g 0 * exp (-h₁ 0) * exp (h₁ z) := by rw [e]
    _ = g 0 * exp (h₁ z - h₁ 0) := by rw [mul_assoc, ← Complex.exp_add]; ring_nf

theorem combinatorics_graph_eq_lem_3230 : IsDiffOnDiffDerivExistsPred := by
  refine ⟨1280, fun g r n hr hg coeff_ne_zero_of_val_lem h_step_hyp_26934 => ?_⟩
  obtain ⟨h, hh, hgh⟩ := has_deriv_deriv_mem_of_diff_on_diff_lem g r hg coeff_ne_zero_of_val_lem
  have h_sum_le_hyp_20 : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := deriv_norm_le_of_diff_on_diff_lem_2 h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have h_ne_zero_hyp_1938 : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have matrix_linear_eq_lem_13028 : z₁ ∈ ball z₁ t := mem_ball_self ht
  have core_arithmetic_prop_lem_2620 : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have h_step_hyp_52890 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((h_sum_le_hyp_20 _ (hsub (core_arithmetic_prop_lem_2620 u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := combinatorics_graph_subset_of_diff_on_diff_lem (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht h_ne_zero_hyp_1938
    (fun u hu => (h_step_hyp_52890 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(h_step_hyp_52890 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have h_cont_hyp_126 := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) supp_coeff_le_of_mvpoly_poly_lem_80 matrix_linear_eq_lem_13028 (core_arithmetic_prop_lem_2620 u hu)
      rw [add_sub_cancel_left] at h_cont_hyp_126
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := h_cont_hyp_126
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have h_step_hyp_6472 : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have h_step_hyp_1328 : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (core_arithmetic_prop_lem_2620 u hu), by linear_combination h_step_hyp_1328⟩
  have hc := combinatorics_graph_le_of_ncard_abs_lem g h r _ n (h z₁) hgh h_step_hyp_26934 h_step_hyp_6472
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end PureShimura.W
