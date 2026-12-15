import Proofs.ConvexMeasure.HyperbolicMatrixNormSum

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs480

open Arithmetic2.Hyperbolic

section h_step_hyp_55834

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma diff_deriv_prop_lem {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma matrix_linear_eq_lem_13148 {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : E) :
    derivDef_60 (fun z => f z + g z) y v = derivDef_60 f y v + derivDef_60 g y v := by
  have h : (fderiv ℝ fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have h2 : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_add (diff_deriv_prop_lem hf y) (diff_deriv_prop_lem hg y)
  simp only [derivDef_60, h, h2, add_apply]
  ring

private lemma matrix_linear_eq_lem_3230 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y v : E) :
    derivDef_60 (fun z => c * f z) y v = c * derivDef_60 f y v := by
  have h : (fderiv ℝ fun z => c * f z) = fun z => c • fderiv ℝ f z :=
    funext fun z => fderiv_const_mul (hf.differentiable (by norm_num) z) c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (diff_deriv_prop_lem hf y) c
  simp only [derivDef_60, h, h2, smul_apply, smul_eq_mul]
  ring

private lemma tensor_liouville_eq_lem_874 (f : E → ℝ) (c : ℝ) (y v : E) :
    derivDef_60 (fun z => f z + c) y v = derivDef_60 f y v := by
  have h : (fderiv ℝ fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  simp only [derivDef_60, h]

private lemma convex_measure_eq_zero_lem_796 : (fun c : ℂ => c.re) = ⇑reCLM := funext fun c => (reCLM_apply c).symm

private lemma deriv_eq_zero_lem_22 (x u : ℂ) : derivDef_60 (fun c : ℂ => c.re) x u = 0 := by
  have h : fderiv ℝ (fun c : ℂ => c.re) = fun _ => reCLM := by
    rw [convex_measure_eq_zero_lem_796]; exact funext fun _ => reCLM.fderiv
  simp [derivDef_60, h]

end h_step_hyp_55834

private lemma polynomial_rings_le_lem_1180 {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ matrixNormSumDef u :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma sqrt_norm_le_lem_6 {n : ℕ} (u : Space2 n) : ‖u‖ ^ 2 ≤ matrixNormSumDef u := by
  have h : ‖u‖ ≤ Real.sqrt (matrixNormSumDef u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (matrixNormSumDef u) ^ 2 := by gcongr
    _ = matrixNormSumDef u := Real.sq_sqrt (polynomial_rings_le_lem_1180 u)

private lemma norm_eq_lem_40 (c : ℂ) : matrixNormSumDef (fun _ : Fin 1 => c) = ‖c‖ ^ 2 := by
  simp [matrixNormSumDef]

private lemma cont_eq_lem_50 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (matrixNormSumDef : (ι → ℂ) → ℝ) := by
  unfold matrixNormSumDef
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)


private lemma poly_ne_zero_lem_62 : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem convex_measure_le_of_poly_lem (hL : IsMatrixExistsPred148) {n : ℕ} {Ω : Set (Space2 n)} {w : Space2 n → ℝ}
    (h_step_hyp_61992 : IsOpen Ω) (hw : ConvexMeasureNs1542 Ω w) (ht : IsConvexMeasureLePred128 Ω w) {y v : Space2 n} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) (P : Polynomial ℂ)
    (hP : ∀ ζ ∈ sphere (0 : ℂ) 1, w (y + ζ • v) ≤ (P.eval ζ).re) : w y ≤ (P.eval 0).re := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact core_arithmetic_eq_lem_15176 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  set L : Space2 n →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j with h_log_abs_hyp_20
  have h_step_hyp_62280 : L v = 1 := by simp [h_log_abs_hyp_20, hj]
  set T : Space2 n →L[ℂ] Space2 n := ContinuousLinearMap.id ℂ (Space2 n) - L.smulRight v with h_step_hyp_60652
  have h_val_lt_hyp_40 : T v = 0 := by simp [h_step_hyp_60652, h_step_hyp_62280]
  set Lp : Space2 n →L[ℂ] Space2 1 := ContinuousLinearMap.pi fun _ => L with h_step_hyp_57410
  have hsub : ∀ z, z - y = (L z - L y) • v + (T z - T y) := by
    intro z
    simp only [h_step_hyp_60652, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  have hdist : ∀ z, dist z (y + (L z - L y) • v) = ‖T z - T y‖ := by
    intro z
    rw [dist_eq_norm]
    congr 1
    rw [sub_add_eq_sub_sub, hsub z]
    abel
  have hLp : ∀ z, matrixNormSumDef (Lp z - Lp y) = ‖L z - L y‖ ^ 2 := by
    intro z
    have : Lp z - Lp y = fun _ => L z - L y := funext fun _ => by simp [h_step_hyp_57410]
    rw [this, norm_eq_lem_40]
  set m := (w y - (P.eval 0).re) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have h_step_hyp_3686 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have h_witt_eq_hyp_12 : (fun ζ : ℂ => y + ζ • v) '' closedBall 0 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ hζ
  obtain ⟨δ0, prop_fld_1244, h_step_hyp_44052⟩ := h_step_hyp_3686.exists_thickening_subset_open h_step_hyp_61992 h_witt_eq_hyp_12
  set G : Space2 n → ℝ := fun z => (P.eval (L z - L y)).re with hG
  have h_cont_hyp_150 : Continuous G := Complex.continuous_re.comp (P.continuous.comp (by fun_prop))
  have h_mem_hyp_2596 : UpperSemicontinuousOn (fun z => w z + -G z) Ω :=
    hw.1.add h_cont_hyp_150.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨u, hu, h_le_hyp_11444⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 h_mem_hyp_2596 m
  have h_compact_hyp_6 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have h_step_hyp_40454 : (fun ζ : ℂ => y + ζ • v) '' sphere 0 1 ⊆ Ω ∩ u := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← h_le_hyp_11444]
    refine ⟨hD ζ (sphere_subset_closedBall hζ), ?_⟩
    have h_mem_hyp_3942 : L (y + ζ • v) - L y = ζ := by simp [h_step_hyp_62280]
    show w _ + -G _ < m
    simp only [hG, h_mem_hyp_3942]
    linarith [hP ζ hζ]
  obtain ⟨h_step_hyp_59176, hδ1, h_coeff_eq_hyp_2⟩ := h_compact_hyp_6.exists_thickening_subset_open (h_step_hyp_61992.inter hu) h_step_hyp_40454
  set η := min δ0 h_step_hyp_59176 / 2 with h_step_hyp_62146
  have h_lt_hyp_1032 : 0 < η := by rw [h_step_hyp_62146]; exact half_pos (lt_min prop_fld_1244 hδ1)
  have h_lt_hyp_718 : η < δ0 := by rw [h_step_hyp_62146]; linarith [min_le_left δ0 h_step_hyp_59176]
  have h_lt_hyp_2060 : η < h_step_hyp_59176 := by rw [h_step_hyp_62146]; linarith [min_le_right δ0 h_step_hyp_59176]
  set K := {z : Space2 n | ‖L z - L y‖ ≤ 1 ∧ ‖T z - T y‖ ≤ η} with h_step_hyp_26958
  have h_step_hyp_17542 : y ∈ K := by simp [h_step_hyp_26958, h_lt_hyp_1032.le]
  have h_subset_hyp_24 : K ⊆ Ω := by
    intro z hz
    apply h_step_hyp_44052
    rw [mem_thickening_iff]
    exact ⟨y + (L z - L y) • v, ⟨L z - L y, by simpa using hz.1, rfl⟩, by rw [hdist]; linarith [hz.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({z : Space2 n | ‖L z - L y‖ ≤ 1} ∩ {z : Space2 n | ‖T z - T y‖ ≤ η})
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (isBounded_closedBall (x := y) (r := ‖v‖ + η)).subset fun z hz => ?_
      rw [mem_closedBall, dist_eq_norm, hsub z]
      calc ‖(L z - L y) • v + (T z - T y)‖ ≤ ‖L z - L y‖ * ‖v‖ + ‖T z - T y‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ 1 * ‖v‖ + η := by gcongr; exacts [hz.1, hz.2]
        _ = ‖v‖ + η := by ring
  obtain ⟨q, h_step_hyp_29984, hq⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, h_step_hyp_17542⟩ hKc (hw.1.mono h_subset_hyp_24)
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    P.continuous.continuousOn
  have hGK : ∀ z ∈ K, -R ≤ G z := by
    intro z hz
    have h1 := hR (L z - L y) (by simpa using hz.1)
    have h2 := Complex.abs_re_le_norm (P.eval (L z - L y))
    simp only [hG]
    linarith [neg_abs_le (P.eval (L z - L y)).re]
  set ε := m / 2 with hε
  set A := (|w q| + |R| + m) / η ^ 2 with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := by rw [hA]; positivity
  have h_step_hyp_17392 : A * η ^ 2 = |w q| + |R| + m := by rw [hA]; field_simp
  set f2 : Space2 n → ℝ := fun z => matrixNormSumDef (Lp z - Lp y) with hf2
  set linear_recurrence_eq_lem_228 : Space2 n → ℝ := fun z => matrixNormSumDef (T z - T y) with h_step_hyp_44570
  set ψ : Space2 n → ℝ := fun z => G z + -ε * f2 z + A * linear_recurrence_eq_lem_228 z + ε with hψ
  have hPs : ContDiff ℝ ∞ (fun c : ℂ => P.eval c) := (P.differentiable.contDiff).restrict_scalars ℝ
  have h_le_hyp_6126 : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : Space2 n => L z - L y) :=
      (L.restrictScalars ℝ).contDiff.sub contDiff_const
    exact reCLM.contDiff.comp (hPs.comp h1)
  have h_step_hyp_38082 : ContDiff ℝ ∞ f2 := cont_eq_lem_50.comp ((Lp.restrictScalars ℝ).contDiff.sub contDiff_const)
  have h_step_hyp_60762 : ContDiff ℝ ∞ linear_recurrence_eq_lem_228 := cont_eq_lem_50.comp ((T.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := ((h_le_hyp_6126.add (contDiff_const.mul h_step_hyp_38082)).add (contDiff_const.mul h_step_hyp_60762)).add
    contDiff_const
  have h_le_hyp_790 : ∀ p, derivDef_60 ψ p v = -ε := by
    intro p
    have two : ∀ f : Space2 n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun f hf => hf.of_le poly_ne_zero_lem_62
    have h_ne_zero_hyp_1506 : derivDef_60 G p v = 0 := by
      have hga : AnalyticAt ℂ ((fun c => P.eval c) ∘ fun z : Space2 n => L z - L y) p :=
        (P.differentiable.analyticAt _).comp ((L.analyticAt p).sub analyticAt_const)
      have := hL.2.1 (Space2 n) ℂ (fun c : ℂ => c.re) (fun z => P.eval (L z - L y)) p v
        (reCLM.contDiff.contDiffAt.of_le poly_ne_zero_lem_62 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun c => (reCLM_apply c))) hga
      rw [deriv_eq_zero_lem_22] at this
      exact this
    have h_step_hyp_49850 : derivDef_60 f2 p v = 1 := by
      change derivDef_60 (matrixNormSumDef ∘ fun z => Lp z - Lp y) p v = 1
      have hga : AnalyticAt ℂ (fun z : Space2 n => Lp z - Lp y) p := (Lp.analyticAt p).sub analyticAt_const
      have := hL.2.1 (Space2 n) (Space2 1) matrixNormSumDef (fun z => Lp z - Lp y) p v
        ((cont_eq_lem_50.of_le poly_ne_zero_lem_62).contDiffAt) hga
      have hd : fderiv ℂ (fun z : Space2 n => Lp z - Lp y) p v = fun _ => 1 := by
        rw [fderiv_sub_const, Lp.fderiv]
        funext i
        simp [h_step_hyp_57410, h_step_hyp_62280]
      rw [hd, (hL.2.2.2 1 _ _).1, norm_eq_lem_40] at this
      simpa using this
    have h_step_hyp_38086 : derivDef_60 linear_recurrence_eq_lem_228 p v = 0 := by
      change derivDef_60 (matrixNormSumDef ∘ fun z => T z - T y) p v = 0
      have hga : AnalyticAt ℂ (fun z : Space2 n => T z - T y) p := (T.analyticAt p).sub analyticAt_const
      have := hL.2.1 (Space2 n) (Space2 n) matrixNormSumDef (fun z => T z - T y) p v
        ((two _ cont_eq_lem_50).contDiffAt) hga
      have hd : fderiv ℂ (fun z : Space2 n => T z - T y) p v = 0 := by
        rw [fderiv_sub_const, T.fderiv, h_val_lt_hyp_40]
      rw [hd, (hL.2.2.2 n _ _).1] at this
      simpa [matrixNormSumDef] using this
    rw [hψ, tensor_liouville_eq_lem_874, matrix_linear_eq_lem_13148 (two _ (h_le_hyp_6126.add (contDiff_const.mul h_step_hyp_38082))) (two _ (contDiff_const.mul h_step_hyp_60762)),
      matrix_linear_eq_lem_13148 (two _ h_le_hyp_6126) (two _ (contDiff_const.mul h_step_hyp_38082)), matrix_linear_eq_lem_3230 (two _ h_step_hyp_38082),
      matrix_linear_eq_lem_3230 (two _ h_step_hyp_60762), h_ne_zero_hyp_1506, h_step_hyp_49850, h_step_hyp_38086]
    ring
  have h_tendsto_hyp_114 : (w - ψ) = fun z => w z + -ψ z := funext fun z => by simp [sub_eq_add_neg]
  have h_step_hyp_21888 : UpperSemicontinuousOn (fun z => w z + -ψ z) K :=
    (hw.1.mono h_subset_hyp_24).add hψs.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨p, h_nat_deg_eq_hyp_32, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, h_step_hyp_17542⟩ hKc h_step_hyp_21888
  have h_step_hyp_47396 : ψ y = (P.eval 0).re + ε := by simp [hψ, hG, hf2, h_step_hyp_44570, matrixNormSumDef]
  have hpy : w y + -ψ y ≤ w p + -ψ p := isMaxOn_iff.1 hp y h_step_hyp_17542
  have h_norm_hyp : G p + -ε * ‖L p - L y‖ ^ 2 + A * matrixNormSumDef (T p - T y) + ε = ψ p := by simp [hψ, hf2, h_step_hyp_44570, hLp]
  have h_step_hyp_46254 := polynomial_rings_le_lem_1180 (T p - T y)
  have hζ1 : ‖L p - L y‖ < 1 := by
    refine lt_of_le_of_ne h_nat_deg_eq_hyp_32.1 fun heq => ?_
    have hpV : p ∈ Ω ∩ u := by
      apply h_coeff_eq_hyp_2
      rw [mem_thickening_iff]
      exact ⟨y + (L p - L y) • v, ⟨L p - L y, by simpa using heq, rfl⟩, by rw [hdist]; linarith [h_nat_deg_eq_hyp_32.2]⟩
    have hlt' : w p + -G p < m := by
      have : p ∈ Ω ∩ (fun z => w z + -G z) ⁻¹' Iio m := by rw [h_le_hyp_11444]; exact hpV
      exact this.2
    rw [heq, one_pow, mul_one] at h_norm_hyp
    have h_eq_hyp_32 := mul_nonneg h_ne_zero_hyp_1368 h_step_hyp_46254
    linarith
  have val_fld_5822 : ‖T p - T y‖ < η := by
    refine lt_of_le_of_ne h_nat_deg_eq_hyp_32.2 fun heq => ?_
    have h1 : η ^ 2 ≤ matrixNormSumDef (T p - T y) := heq ▸ sqrt_norm_le_lem_6 _
    have h2 : A * η ^ 2 ≤ A * matrixNormSumDef (T p - T y) := mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_1368
    have h3 : ‖L p - L y‖ ^ 2 ≤ 1 := by
      have := h_nat_deg_eq_hyp_32.1
      nlinarith [norm_nonneg (L p - L y)]
    have h4 := hGK p h_nat_deg_eq_hyp_32
    have h5 : w p ≤ w q := isMaxOn_iff.1 hq p h_nat_deg_eq_hyp_32
    have core_arithmetic_eq_lem_23628 := le_abs_self (w q)
    have h7 := le_abs_self R
    have h_dvd_hyp_98 : ε * ‖L p - L y‖ ^ 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 (by rw [hε]; linarith)
    rw [neg_mul] at h_norm_hyp
    linarith
  have h_ideal_norm_ideal_ne_zero_hyp_6 : K ∈ 𝓝 p := by
    have hUo : IsOpen ({z : Space2 n | ‖L z - L y‖ < 1} ∩ {z : Space2 n | ‖T z - T y‖ < η}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨hζ1, val_fld_5822⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hloc : IsLocalMax (w - ψ) p := by rw [h_tendsto_hyp_114]; exact hp.isLocalMax h_ideal_norm_ideal_ne_zero_hyp_6
  have := ht p (h_subset_hyp_24 h_nat_deg_eq_hyp_32) ψ hψs hloc v
  rw [h_le_hyp_790 p] at this
  linarith

end Arithmetic2.Hyperbolic.ConvexMeasureNs480
