import Proofs.Measure.MeasureIntegralMatrix

noncomputable section
open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureComplexNs4

open aux_sym_5167.AuxNs5459

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma deriv_eventually_lem {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
  (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)

private lemma deriv_lem_28 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) :
    DifferentiableAt ℝ (fderiv ℝ f) y :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

private lemma deriv_lem_15 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f + g)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f + g) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ g := by
    filter_upwards [deriv_eventually_lem hf, deriv_eventually_lem hg] with z hfz h_step_5611
    exact fderiv_add hfz h_step_5611
  rw [h.fderiv_eq]
  exact fderiv_add (deriv_lem_28 hf) (deriv_lem_28 hg)

private lemma deriv_lem_29 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    fderiv ℝ (fderiv ℝ (f - g)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ g) y := by
  have h : fderiv ℝ (f - g) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ g := by
    filter_upwards [deriv_eventually_lem hf, deriv_eventually_lem hg] with z hfz h_step_5611
    exact fderiv_sub hfz h_step_5611
  rw [h.fderiv_eq]
  exact fderiv_sub (deriv_lem_28 hf) (deriv_lem_28 hg)

theorem aux_eq_lem_15540 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    aux_sym_3547 (f + g) y v = aux_sym_3547 f y v + aux_sym_3547 g y v := by
  simp only [aux_sym_3547, deriv_lem_15 hf hg]
  simp
  ring

private lemma aux_eq_lem_13675 {f g : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v : E) :
    aux_sym_3547 (f - g) y v = aux_sym_3547 f y v - aux_sym_3547 g y v := by
  simp only [aux_sym_3547, deriv_lem_29 hf hg]
  simp
  ring

theorem aux_eq_lem_3933 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (c : ℝ) (v : E) :
    aux_sym_3547 (fun z => c * f z) y v = c * aux_sym_3547 f y v := by
  have h : fderiv ℝ (fun z => c * f z) =ᶠ[𝓝 y] fun z => c • fderiv ℝ f z := by
    filter_upwards [deriv_eventually_lem hf] with z hz
    exact fderiv_const_mul hz c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (deriv_lem_28 hf) c
  simp only [aux_sym_3547, h.fderiv_eq, h2]
  simp
  ring

private lemma deriv_le_lem {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hm : IsLocalMin f y) (u : E) : 0 ≤ fderiv ℝ (fderiv ℝ f) y u u := by
  by_contra hneg
  rw [not_le] at hneg
  set L := fderiv ℝ (fderiv ℝ f) y
  set g : ℝ → ℝ := fun t => fderiv ℝ f (y + t • u) u with hg
  have h_step_39849 : ∀ x : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u x := fun x => by
    simpa using ((hasDerivAt_id x).smul_const u).const_add y
  have hL : HasFDerivAt (fderiv ℝ f) L y := (deriv_lem_28 hf).hasFDerivAt
  have hg0 : g 0 = 0 := by simp [hg, hm.fderiv_eq_zero]
  have hgd : HasDerivAt g (L u u) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (y + t • u)) (L u) 0 := by
      have hL' : HasFDerivAt (fderiv ℝ f) L (y + (0 : ℝ) • u) := by simpa using hL
      exact hL'.comp_hasDerivAt (0 : ℝ) (h_step_39849 0)
    have := h1.clm_apply (hasDerivAt_const (0 : ℝ) u)
    simpa [hg] using this
  have h_step_36288 : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t < 0 := by
    have hs := hgd.tendsto_slope_zero_right
    have : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) < 0 :=
      hs.eventually (gt_mem_nhds hneg)
    filter_upwards [this, self_mem_nhdsWithin] with t ht h_step_12154
    simp only [zero_add, hg0, sub_zero, smul_eq_mul] at ht
    exact (mul_neg_iff.mp ht).elim (fun h => h.2) fun h => absurd h.1 (not_lt.mpr (inv_pos.mpr h_step_12154).le)
  have hcont : Continuous fun t : ℝ => y + t • u := by fun_prop
  have htend : Tendsto (fun t : ℝ => y + t • u) (𝓝 0) (𝓝 y) := by simpa using hcont.tendsto 0
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (y + t • u) :=
    htend.eventually (deriv_eventually_lem hf)
  have aux_sym_2099 : ∀ᶠ t in 𝓝 (0 : ℝ), f y ≤ f (y + t • u) := htend.eventually hm
  obtain ⟨a, ha, hA⟩ := Metric.eventually_nhds_iff_ball.mp (hdiff.and aux_sym_2099)
  obtain ⟨b, hb, hB⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp h_step_36288)
  set t := min (a / 2) (b / 2) with ht
  have h_step_12154 : 0 < t := lt_min (half_pos ha) (by have := hb; simp at this; linarith)
  have aux_sym_8993 : t < b := by
    have : (0 : ℝ) < b := by simpa using hb
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have aux_sym_7163 : ∀ s ∈ Icc 0 t, s ∈ ball (0 : ℝ) a := fun s hs => by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt hs.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha))
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => f (y + s • u)) g h_step_12154
    (fun s hs => ((hA s (aux_sym_7163 s hs)).1.hasFDerivAt.comp_hasDerivAt s (h_step_39849 s)).continuousAt.continuousWithinAt)
    (fun s hs => by
      exact (hA s (aux_sym_7163 s (Ioo_subset_Icc_self hs))).1.hasFDerivAt.comp_hasDerivAt s (h_step_39849 s))
  have aux_sym_8786 : g c < 0 := hB ⟨hc.1, lt_trans hc.2 aux_sym_8993⟩
  have hft := (hA t (aux_sym_7163 t ⟨h_step_12154.le, le_rfl⟩)).2
  rw [hcs] at aux_sym_8786
  simp only [zero_smul, add_zero, sub_zero] at aux_sym_8786
  have : f (y + t • u) - f y < 0 := by
    have := div_neg_iff.mp aux_sym_8786
    rcases this with h | h
    · exact absurd h.2 (not_lt.mpr h_step_12154.le)
    · exact h.1
  linarith

theorem aux_le_lem_1226 {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (hm : IsLocalMin f y) (v : E) :
    0 ≤ aux_sym_3547 f y v := by
  unfold aux_sym_3547
  have := deriv_le_lem hf hm v
  have := deriv_le_lem hf hm (I • v)
  positivity

theorem aux_le_lem_8248 {w ψ : E → ℝ} {y : E} (hw : ContDiffAt ℝ 2 w y) (hψ : ContDiffAt ℝ 2 ψ y)
    (hm : IsLocalMax (w - ψ) y) (v : E) : aux_sym_3547 w y v ≤ aux_sym_3547 ψ y v := by
  have aux_sym_2099 : IsLocalMin (ψ - w) y := by
    have := hm.neg
    simpa [neg_sub, Pi.neg_def, Pi.sub_def] using this
  have := aux_le_lem_1226 (hψ.sub hw) aux_sym_2099 v
  rw [show (fun x => ψ x - w x) = ψ - w from rfl, aux_eq_lem_13675 hψ hw] at this
  linarith

variable {n : ℕ}

private lemma eq_of_complex_lem_607 (g : AuxStruct22 n → ℂ) (y w : AuxStruct22 n) (r : ℝ) :
    aux_sym_1609 g y (r • w) = r * aux_sym_1609 g y w := by
  simp only [aux_sym_1609]
  rw [show I • (r • w) = r • (I • w) from smul_comm _ _ _, map_smul, map_smul]
  simp only [Complex.real_smul]
  ring

private lemma eq_of_complex_lem_277 (g : AuxStruct22 n → ℂ) (y w : AuxStruct22 n) : aux_sym_1609 g y (I • w) = -I * aux_sym_1609 g y w := by
  simp only [aux_sym_1609, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring_nf
  rw [I_sq]
  ring

private lemma eq_of_complex_lem_858 (g : AuxStruct22 n → ℂ) (y w z : AuxStruct22 n) : aux_sym_1609 g y (w + z) = aux_sym_1609 g y w + aux_sym_1609 g y z := by
  simp only [aux_sym_1609, smul_add, map_add]
  ring

private lemma eq_of_complex_lem_1007 (g : AuxStruct22 n → ℂ) (y w : AuxStruct22 n) (c : ℂ) :
    aux_sym_1609 g y (c • w) = (starRingEnd ℂ) c * aux_sym_1609 g y w := by
  have hc : c • w = (c.re : ℝ) • w + (c.im : ℝ) • (I • w) := by
    conv_lhs => rw [← re_add_im c]
    rw [add_smul, mul_comm, mul_smul, Complex.coe_smul, Complex.coe_smul]
    congr 1
    exact smul_comm _ _ _
  rw [hc, eq_of_complex_lem_858, eq_of_complex_lem_607, eq_of_complex_lem_607, eq_of_complex_lem_277]
  apply Complex.ext <;> simp

private lemma sum_eq_of_complex_lem_60 (g : AuxStruct22 n → ℂ) (y v : AuxStruct22 n) :
    aux_sym_1609 g y v = ∑ j, (starRingEnd ℂ) (v j) * aux_sym_1609 g y (aux_decl_1015 j) := by
  have aux_sym_6589 : v = ∑ j, v j • aux_decl_1015 j := by
    ext i
    simp [aux_decl_1015, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [aux_sym_6589]
  have : ∀ s : Finset (Fin n), aux_sym_1609 g y (∑ j ∈ s, v j • aux_decl_1015 j) = ∑ j ∈ s, (starRingEnd ℂ) (v j) * aux_sym_1609 g y (aux_decl_1015 j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have := eq_of_complex_lem_607 g y 0 0
      simpa using this
    | insert a s aux_sym_10975 ih => rw [Finset.sum_insert aux_sym_10975, Finset.sum_insert aux_sym_10975, eq_of_complex_lem_858, eq_of_complex_lem_1007, ih]
  exact this _

theorem norm_le_of_complex_lem_58 {g : AuxStruct22 n → ℂ} {y : AuxStruct22 n} (_hg : DifferentiableAt ℝ g y) (v : AuxStruct22 n) :
    ‖aux_sym_1609 g y v‖ ^ 2 ≤ (∑ j, ‖aux_sym_1609 g y (aux_decl_1015 j)‖ ^ 2) * aux_sym_1914 v := by
  rw [sum_eq_of_complex_lem_60]
  have h1 : ‖∑ j, (starRingEnd ℂ) (v j) * aux_sym_1609 g y (aux_decl_1015 j)‖ ≤ ∑ j, ‖v j‖ * ‖aux_sym_1609 g y (aux_decl_1015 j)‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖v j‖) fun j => ‖aux_sym_1609 g y (aux_decl_1015 j)‖
  calc ‖∑ j, (starRingEnd ℂ) (v j) * aux_sym_1609 g y (aux_decl_1015 j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖aux_sym_1609 g y (aux_decl_1015 j)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [aux_sym_1914, mul_comm]

end aux_sym_5167.AuxNs5459.AuxNs3344.AuxNs1213.MeasureComplexNs4
