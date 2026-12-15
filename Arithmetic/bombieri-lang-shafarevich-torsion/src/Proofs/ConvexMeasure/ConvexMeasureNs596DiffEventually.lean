import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs596

open Arithmetic2.Hyperbolic

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma diff_eventually_lem {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)

private lemma diff_deriv_prop_lem_2 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma deriv_eq_lem_416 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [diff_eventually_lem hf, diff_eventually_lem hg] with z hfz h_ne_zero_hyp_186
    exact fderiv_add hfz h_ne_zero_hyp_186
  rw [h.fderiv_eq]
  exact fderiv_add (diff_deriv_prop_lem_2 hf) (diff_deriv_prop_lem_2 hg)

private lemma deriv_eq_lem_704 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f - g)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f - g) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [diff_eventually_lem hf, diff_eventually_lem hg] with z hfz h_ne_zero_hyp_186
    exact fderiv_sub hfz h_ne_zero_hyp_186
  rw [h.fderiv_eq]
  exact fderiv_sub (diff_deriv_prop_lem_2 hf) (diff_deriv_prop_lem_2 hg)

theorem matrix_linear_eq_lem_13148 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    derivDef_60 (f + g) y v = derivDef_60 f y v + derivDef_60 g y v := by
  simp only [derivDef_60, deriv_eq_lem_416 hf hg]
  simp
  ring

private lemma core_arithmetic_eq_lem_21254 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    derivDef_60 (f - g) y v = derivDef_60 f y v - derivDef_60 g y v := by
  simp only [derivDef_60, deriv_eq_lem_704 hf hg]
  simp
  ring

theorem matrix_linear_eq_lem_3230 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (c : ℝ) (v : E) :
    derivDef_60 (fun z => c * f z) y v = c * derivDef_60 f y v := by
  have h : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [diff_eventually_lem hf] with z hz
    exact fderiv_const_mul hz c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (diff_deriv_prop_lem_2 hf) c
  simp only [derivDef_60, h.fderiv_eq, h2]
  simp
  ring

private lemma deriv_le_lem {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hm : IsLocalMin f y) (u : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hneg
  rw [not_le] at hneg
  set L := fderiv ℝ (fderiv ℝ f) y
  set g : ℝ → ℝ := fun t => fderiv ℝ f (y + t • u) u with hg
  have h_step_hyp_45128 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add y
  have hL : HasFDerivAt (fderiv ℝ f) L y := (diff_deriv_prop_lem_2 hf).hasFDerivAt
  have hg0 : g 0 = 0 := by simp [hg, hm.fderiv_eq_zero]
  have hgd : HasDerivAt g (L u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u)) (L u) 0 := by
      have hL' : HasFDerivAt (fderiv ℝ f) L (y + (0 : ℝ) • u) := by simpa using hL
      exact hL'.comp_hasDerivAt (0 : ℝ) (h_step_hyp_45128 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [hg] using this
  have h_eventually_hyp_148 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hs := hgd.tendsto_slope_zero_right
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht h_lt_hyp_462
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun h => h.2) fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr h_lt_hyp_462).le)
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using hcont.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (y + t • u) :=
    htend.eventually (diff_eventually_lem hf)
  have artin_galois_exists_of_submodule_matrix_lem : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := htend.eventually hm
  obtain ⟨a, ha, hA⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and artin_galois_exists_of_submodule_matrix_lem)
  obtain ⟨b, hb, hB⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp h_eventually_hyp_148)
  set t := min (a / 2) (b / 2) with ht
  have h_lt_hyp_462 : 0 < t := lt_min (half_pos ha) (by have := hb; simp at this; linarith)
  have val_prod_le_lem_4 : t < b := by
    have : (0 : ℝ) < b := by simpa using hb
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have core_arithmetic_prop_lem_2528 : ∀ s ∈ Icc 0 t, s ∈ ball (0 : ℝ) a := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u)) g h_lt_hyp_462
    (fun s hs => ((hA s (core_arithmetic_prop_lem_2528 s hs)).1.hasFDerivAt.comp_hasDerivAt s (h_step_hyp_45128 s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      exact (hA s (core_arithmetic_prop_lem_2528 s (Ioo_subset_Icc_self hs))).1.hasFDerivAt.comp_hasDerivAt s (h_step_hyp_45128 s))
  have matrix_linear_mem_lem_2216 : g c < 0 := hB ⟨hc.1, lt_trans hc.2 val_prod_le_lem_4⟩
  have hft := (hA t (core_arithmetic_prop_lem_2528 t ⟨h_lt_hyp_462.le, le_rfl⟩)).2
  rw [hcs] at matrix_linear_mem_lem_2216
  simp only [zero_smul, add_zero, sub_zero] at matrix_linear_mem_lem_2216
  have : f (y + t • u) - f y < 0 := by
    have := div_neg_iff.mp matrix_linear_mem_lem_2216
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr h_lt_hyp_462.le)
    · exact h.1
  linarith

theorem convex_measure_le_lem_510 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hm : IsLocalMin f y) (v : E) :
    0 ≤ derivDef_60 f y v := by
  unfold derivDef_60
  have := deriv_le_lem hf hm v
  have := deriv_le_lem hf hm (I • v)
  positivity

theorem convex_measure_le_lem_3340 {w ψ : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) (hψ : ContDiffAt ℝ 2 ψ y)
    (hm : IsLocalMax (w - ψ) y) (v : E) : derivDef_60 w y v ≤ derivDef_60 ψ y v := by
  have artin_galois_exists_of_submodule_matrix_lem : IsLocalMin (ψ - w) y := by
    have := hm.neg
    simpa [neg_sub, Pi.neg_def, Pi.sub_def] using this
  have := convex_measure_le_lem_510 (hψ.sub hw) artin_galois_exists_of_submodule_matrix_lem v
  rw [show (fun x => ψ x - w x) = ψ - w from rfl, core_arithmetic_eq_lem_21254 hψ hw] at this
  linarith

variable {n : ℕ}

private lemma convex_measure_eq_lem_4282 (g : Space2 n → ℂ) (y w : Space2 n) (r : ℝ) :
    derivDef_32 g y (r • w) = r * derivDef_32 g y w := by
  simp only [derivDef_32]
  rw [show I • (r • w) = r • (I • w) from smul_comm _ _ _, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma convex_measure_eq_lem_2024 (g : Space2 n → ℂ) (y w : Space2 n) : derivDef_32 g y (I • w) = -I * derivDef_32 g y w := by
  simp only [derivDef_32, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring_nf
  rw [I_sq]
  ring

private lemma convex_measure_eq_lem_5888 (g : Space2 n → ℂ) (y w z : Space2 n) : derivDef_32 g y (w + z) = derivDef_32 g y w + derivDef_32 g y z := by
  simp only [derivDef_32, smul_add, map_add]
  ring

private lemma convex_measure_eq_lem_6874 (g : Space2 n → ℂ) (y w : Space2 n) (c : ℂ) :
    derivDef_32 g y (c • w) = (starRingEnd ℂ) c * derivDef_32 g y w := by
  have hc : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (I • w) := by
    conv_lhs => rw [← re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    exact smul_comm _ _ _
  rw [hc, convex_measure_eq_lem_5888, convex_measure_eq_lem_4282, convex_measure_eq_lem_4282, convex_measure_eq_lem_2024]
  apply Complex.ext <;> simp

private lemma sum_eq_lem_1526 (g : Space2 n → ℂ) (y v : Space2 n) :
    derivDef_32 g y v = ∑ j, (starRingEnd ℂ) (v j) * derivDef_32 g y (convexMeasureDef_898 j) := by
  have core_arithmetic_eq_lem_15176 : v = ∑ j, v j • convexMeasureDef_898 j := by
    ext i
    simp [convexMeasureDef_898, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [core_arithmetic_eq_lem_15176]
  have : ∀ s : Finset (Fin n), derivDef_32 g y (∑ j ∈ s, v j • convexMeasureDef_898 j) = ∑ j ∈ s, (starRingEnd ℂ) (v j) * derivDef_32 g y (convexMeasureDef_898 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := convex_measure_eq_lem_4282 g y 0 0
      simpa using this
    | insert a s convex_measure_prop_lem_1812 ih => rw [Finset.sum_insert convex_measure_prop_lem_1812, Finset.sum_insert convex_measure_prop_lem_1812, convex_measure_eq_lem_5888, convex_measure_eq_lem_6874, ih]
  exact this _

theorem norm_le_lem_336 {g : Space2 n → ℂ} {y : Space2 n} (_hg : DifferentiableAt ℝ g y) (v : Space2 n) :
    ‖derivDef_32 g y v‖ ^ 2 ≤ (∑ j, ‖derivDef_32 g y (convexMeasureDef_898 j)‖ ^ 2) * matrixNormSumDef v := by
  rw [sum_eq_lem_1526]
  have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * derivDef_32 g y (convexMeasureDef_898 j)‖ ≤ ∑ j, ‖v j‖ * ‖derivDef_32 g y (convexMeasureDef_898 j)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) fun j => ‖derivDef_32 g y (convexMeasureDef_898 j)‖
  calc ‖∑ j, (starRingEnd ℂ) (v j) * derivDef_32 g y (convexMeasureDef_898 j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖derivDef_32 g y (convexMeasureDef_898 j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [matrixNormSumDef, mul_comm]

end Arithmetic2.Hyperbolic.ConvexMeasureNs1032.ConvexMeasureNs312.ConvexMeasureNs596
