import Mathlib

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs1764.MeasureEuclideanNs

variable {d : ℕ}

private lemma deriv_of_euclidean_lem {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)

private lemma deriv_lem_29 {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (f - g)) y v v = fderiv ℝ (fderiv ℝ f) y v v - fderiv ℝ (fderiv ℝ g) y v v := by
  have h1 : fderiv ℝ (f - g) = fderiv ℝ f - fderiv ℝ g := by
    funext x
    exact fderiv_sub (hf.differentiable (by simp) x) (hg.differentiable (by simp) x)
  rw [h1, fderiv_sub (deriv_of_euclidean_lem hf y) (deriv_of_euclidean_lem hg y)]
  rfl

private lemma deriv_norm_eq_lem (c : ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => c * ‖x‖ ^ 2)) y v v = 2 * c * ‖v‖ ^ 2 := by
  have h1 : fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => c * ‖x‖ ^ 2) =
      fun x => c • fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ 2) x := by
    funext x
    exact fderiv_const_mul ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero x) c
  rw [h1, fderiv_norm_sq]
  have h2 : (fun x : EuclideanSpace ℝ (Fin d) => c • (2 • ⇑(innerSL ℝ (E := EuclideanSpace ℝ (Fin d)))) x) =
      ⇑(c • (2 • innerSL ℝ (E := EuclideanSpace ℝ (Fin d)))) := by
    funext x; simp
  rw [h2, ContinuousLinearMap.fderiv]
  simp
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  ring

private lemma deriv_le_lem_4 {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) {y : EuclideanSpace ℝ (Fin d)}
    (hmax : IsLocalMax f y) (v : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fderiv ℝ f) y v v ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  set c := fderiv ℝ (fderiv ℝ f) y v v
  set g : ℝ → ℝ := fun t => f (y + t • v) with h_step_45057
  set D : ℝ → ℝ := fun t => fderiv ℝ f (y + t • v) v with h_step_7547
  have h_step_39849 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => y + s • v) v t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const v).const_add y
  have hg : ∀ t, HasDerivAt g (D t) t := fun t =>
    ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t (h_step_39849 t)
  have hD : HasDerivAt D c 0 := by
    have h2 : HasFDerivAt (fun x => fderiv ℝ f x v) ((fderiv ℝ (fderiv ℝ f) y).flip v)
        (y + (0 : ℝ) • v) := by
      simp only [zero_smul, add_zero]
      exact ((deriv_of_euclidean_lem hf y).hasFDerivAt.clm_apply (hasFDerivAt_const v y)).congr_fderiv
        (by ext u; simp)
    exact h2.comp_hasDerivAt (0 : ℝ) (h_step_39849 0)
  have htend : Tendsto (fun s : ℝ => y + s • v) (𝓝 0) (𝓝 y) := by
    simpa using (h_step_39849 0).continuousAt.tendsto
  have hD0 : D 0 = 0 := by
    have h_step_19001 : IsLocalMax g 0 := by
      simpa [IsLocalMax, IsMaxFilter, h_step_45057] using htend.eventually hmax
    exact h_step_19001.hasDerivAt_eq_zero (hg 0)
  have h_step_44231 := hD.tendsto_slope_zero_right
  have h_step_2205 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < D t := by
    filter_upwards [h_step_44231.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with t ht h_step_12154
    simp only [zero_add, hD0, sub_zero, smul_eq_mul] at ht
    exact (mul_pos_iff_of_pos_left (inv_pos.2 h_step_12154)).1 ht
  have h_step_39440 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ≤ g 0 := by
    have := (htend.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually hmax
    simpa [h_step_45057] using this
  obtain ⟨δ, hδ, h_step_55829⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h_step_2205.and h_step_39440)
  obtain ⟨t, ht⟩ : (Ioo (0 : ℝ) δ).Nonempty := nonempty_Ioo.2 hδ
  obtain ⟨ξ, hξ, h_step_23702⟩ := exists_hasDerivAt_eq_slope g D ht.1
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
  have h_step_14463 : 0 < D ξ := (h_step_55829 ⟨hξ.1, hξ.2.trans ht.2⟩).1
  have hgt : g t ≤ g 0 := (h_step_55829 ht).2
  rw [h_step_23702] at h_step_14463
  have : 0 < g t - g 0 := by
    have h3 := h_step_14463
    rw [lt_div_iff₀ (sub_pos.2 ht.1)] at h3
    simpa using h3
  linarith

theorem euclidean_dist_le_of_deriv_lem (hd : 0 < d) (w h : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ}
    (hr : 0 < r) (hw : UpperSemicontinuousOn w (closedBall 0 r))
    (hsub : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → IsLocalMax (w - ψ) y →
      0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1))
    (hh : ContDiff ℝ ∞ h)
    (h_step_51591 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ h) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0)
    (hle : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r, w y ≤ h y) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r, w y ≤ h y := by
  intro y hy
  have hq : ∀ ε : ℝ, ∀ z, ∑ j, fderiv ℝ (fderiv ℝ (h - fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2)) z
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = -(2 * ε * d) := by
    intro ε z
    simp_rw [deriv_lem_29 hh (contDiff_const.mul (contDiff_norm_sq ℝ)), deriv_norm_eq_lem,
      Finset.sum_sub_distrib, h_step_51591, PiLp.norm_single]
    simp
    ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (r ^ 2 + 1) with h_step_14735
  have hε : 0 < ε := div_pos hδ (by positivity)
  have h_step_40268 : ε * r ^ 2 ≤ δ := by
    rw [h_step_14735, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  set φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => w x + (ε * ‖x‖ ^ 2 - h x) with h_step_6776
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2 - h x) :=
    (continuous_const.mul (continuous_norm.pow 2)).sub hh.continuous
  have hφ : UpperSemicontinuousOn φ (closedBall 0 r) :=
    hw.add (hcont.upperSemicontinuous.upperSemicontinuousOn _)
  obtain ⟨z, hz, h_step_43353⟩ := hφ.exists_isMaxOn (nonempty_closedBall.2 hr.le) (isCompact_closedBall 0 r)
  have hzs : z ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r := by
    by_contra hns
    have hzb : z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [mem_ball_zero_iff]
      rw [mem_closedBall_zero_iff] at hz
      rw [mem_sphere_zero_iff_norm] at hns
      exact lt_of_le_of_ne hz hns
    have hloc : IsLocalMax (w - (h - fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2)) z := by
      filter_upwards [isOpen_ball.mem_nhds hzb] with x hx
      have : φ x ≤ φ z := h_step_43353 (ball_subset_closedBall hx)
      simp only [h_step_6776] at this
      simp only [Pi.sub_apply]
      linarith
    have := hsub z hzb (h - fun x : EuclideanSpace ℝ (Fin d) => ε * ‖x‖ ^ 2) (hh.sub (contDiff_const.mul (contDiff_norm_sq ℝ))) hloc
    rw [hq] at this
    have : (0 : ℝ) < 2 * ε * d := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                     positivity
    linarith
  have h1 : φ y ≤ φ z := h_step_43353 hy
  have h2 := hle z hzs
  have h_step_45960 : ‖z‖ = r := mem_sphere_zero_iff_norm.1 hzs
  simp only [h_step_6776, h_step_45960] at h1
  nlinarith [sq_nonneg ‖y‖, mul_nonneg hε.le (sq_nonneg ‖y‖)]


theorem euclidean_dist_eq_zero_of_deriv_lem (hd : 0 < d) (F : EuclideanSpace ℝ (Fin d) → ℝ) {r : ℝ} (hr : 0 < r)
    (hF : ContDiff ℝ ∞ F)
    (h_step_51591 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0)
    (h0 : ∀ y ∈ sphere (0 : EuclideanSpace ℝ (Fin d)) r, F y = 0) :
    ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) r, F y = 0 := by
  have h_step_6247 : ∀ G : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ G →
      (∀ y, ∑ j, fderiv ℝ (fderiv ℝ G) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0) →
      ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r, ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ ψ → IsLocalMax (G - ψ) y →
      0 ≤ ∑ j, fderiv ℝ (fderiv ℝ ψ) y (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) := by
    intro G hG h_step_46039 y _ ψ hψ hmax
    have hj := fun j : Fin d => deriv_le_lem_4 (f := G - ψ) (hG.sub hψ) hmax (EuclideanSpace.single j 1)
    simp only [deriv_lem_29 hG hψ] at hj
    have hs := Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) => hj j)
    rw [Finset.sum_sub_distrib, h_step_46039] at hs
    linarith
  have h_step_51736 : ContDiff ℝ ∞ (0 : EuclideanSpace ℝ (Fin d) → ℝ) := contDiff_const
  have h_step_11260 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ)) y
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0 := by
    intro y
    have : fderiv ℝ (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
      funext x; exact fderiv_const_apply (0 : ℝ)
    simp [this]
  have h_step_28063 : ∀ y, ∑ j, fderiv ℝ (fderiv ℝ (-F)) y
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) = 0 := by
    intro y
    have hn : -F = 0 - F := (zero_sub F).symm
    rw [hn]
    simp_rw [deriv_lem_29 h_step_51736 hF, Finset.sum_sub_distrib]
    rw [h_step_11260, h_step_51591]; simp
  intro y hy
  have hA := euclidean_dist_le_of_deriv_lem hd F 0 hr (hF.continuous.upperSemicontinuous.upperSemicontinuousOn _)
    (h_step_6247 F hF h_step_51591) h_step_51736 h_step_11260 (fun z hz => by simp [h0 z hz]) y hy
  have hB := euclidean_dist_le_of_deriv_lem hd (-F) 0 hr (hF.neg.continuous.upperSemicontinuous.upperSemicontinuousOn _)
    (h_step_6247 (-F) hF.neg h_step_28063) h_step_51736 h_step_11260 (fun z hz => by simp [h0 z hz]) y hy
  simp only [Pi.zero_apply, Pi.neg_apply] at hA hB
  linarith


end aux_sym_5167.AuxNs5459.AuxNs1764.MeasureEuclideanNs
