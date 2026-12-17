import Proofs.Measure.MeasureIntegralMatrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasurePolyNs

open aux_sym_5167.AuxNs5459

section h_step_49456

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma deriv_lem_18 {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)

private lemma aux_eq_lem_15540 {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (y v : E) :
    aux_sym_3547 (fun z => f z + g z) y v = aux_sym_3547 f y v + aux_sym_3547 g y v := by
  have h : (fderiv ℝ fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_add (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have h2 : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    fderiv_add (deriv_lem_18 hf y) (deriv_lem_18 hg y)
  simp only [aux_sym_3547, h, h2, add_apply]
  ring

private lemma aux_eq_lem_3933 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (y v : E) :
    aux_sym_3547 (fun z => c * f z) y v = c * aux_sym_3547 f y v := by
  have h : (fderiv ℝ fun z => c * f z) = fun z => c • fderiv ℝ f z :=
    funext fun z => fderiv_const_mul (hf.differentiable (by norm_num) z) c
  have h2 : fderiv ℝ (fun z => c • fderiv ℝ f z) y = c • fderiv ℝ (fderiv ℝ f) y :=
    fderiv_const_smul (deriv_lem_18 hf y) c
  simp only [aux_sym_3547, h, h2, smul_apply, smul_eq_mul]
  ring

private lemma aux_eq_lem_15146 (f : E → ℝ) (c : ℝ) (y v : E) :
    aux_sym_3547 (fun z => f z + c) y v = aux_sym_3547 f y v := by
  have h : (fderiv ℝ fun z => f z + c) = fderiv ℝ f := funext fun z => fderiv_add_const c
  simp only [aux_sym_3547, h]

private lemma complex_eq_lem_510 : (fun c : ℂ => c.re) = ⇑reCLM := funext fun c => (reCLM_apply c).symm

private lemma complex_eq_zero_lem_5 (x u : ℂ) : aux_sym_3547 (fun c : ℂ => c.re) x u = 0 := by
  have h : fderiv ℝ (fun c : ℂ => c.re) = fun _ => reCLM := by
    rw [complex_eq_lem_510]; exact funext fun _ => reCLM.fderiv
  simp [aux_sym_3547, h]

end h_step_49456

private lemma aux_sym_6697 {ι : Type} [Fintype ι] (u : ι → ℂ) : 0 ≤ aux_sym_1914 u :=
  Finset.sum_nonneg fun i _ => by positivity

private lemma norm_le_lem_191 {n : ℕ} (u : AuxStruct22 n) : ‖u‖ ^ 2 ≤ aux_sym_1914 u := by
  have h : ‖u‖ ≤ Real.sqrt (aux_sym_1914 u) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun k _ => by positivity) (Finset.mem_univ i)
  calc ‖u‖ ^ 2 ≤ Real.sqrt (aux_sym_1914 u) ^ 2 := by gcongr
    _ = aux_sym_1914 u := Real.sq_sqrt (aux_sym_6697 u)

private lemma norm_eq_of_complex_lem_6 (c : ℂ) : aux_sym_1914 (fun _ : Fin 1 => c) = ‖c‖ ^ 2 := by
  simp [aux_sym_1914]

private lemma aux_lem_2878 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (aux_sym_1914 : (ι → ℂ) → ℝ) := by
  unfold aux_sym_1914
  refine ContDiff.sum fun i _ => ?_
  exact (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)


private lemma aux_le_lem_10253 : (2 : WithTop ℕ∞) ≤ ∞ := by
  exact WithTop.coe_le_coe.2 le_top

theorem eval_le_of_poly_complex_lem_2 (hL : matrixComplexAnalyticDef_2) {n : ℕ} {Ω : Set (AuxStruct22 n)} {w : AuxStruct22 n → ℝ}
    (h_step_54887 : IsOpen Ω) (hw : AuxNs4801 Ω w) (ht : auxDef_12526 Ω w) {y v : AuxStruct22 n} (aux_sym_6589 : v ≠ 0)
    (hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • v ∈ Ω) (P : Polynomial ℂ)
    (hP : ∀ ζ ∈ sphere (0 : ℂ) 1, w (y + ζ • v) ≤ (P.eval ζ).re) : w y ≤ (P.eval 0).re := by
  by_contra hlt
  replace hlt := lt_of_not_ge hlt
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    exact aux_sym_6589 (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  set L : AuxStruct22 n →L[ℂ] ℂ := (v j)⁻¹ • ContinuousLinearMap.proj j with h_step_47527
  have h_step_55136 : L v = 1 := by simp [h_step_47527, hj]
  set T : AuxStruct22 n →L[ℂ] AuxStruct22 n := ContinuousLinearMap.id ℂ (AuxStruct22 n) - L.smulRight v with h_step_53689
  have h_step_52567 : T v = 0 := by simp [h_step_53689, h_step_55136]
  set Lp : AuxStruct22 n →L[ℂ] AuxStruct22 1 := ContinuousLinearMap.pi fun _ => L with h_step_50817
  have hsub : ∀ z, z - y = (L z - L y) • v + (T z - T y) := by
    intro z
    simp only [h_step_53689, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_smul]
    abel
  have hdist : ∀ z, dist z (y + (L z - L y) • v) = ‖T z - T y‖ := by
    intro z
    rw [dist_eq_norm]
    congr 1
    rw [sub_add_eq_sub_sub, hsub z]
    abel
  have hLp : ∀ z, aux_sym_1914 (Lp z - Lp y) = ‖L z - L y‖ ^ 2 := by
    intro z
    have : Lp z - Lp y = fun _ => L z - L y := funext fun _ => by simp [h_step_50817]
    rw [this, norm_eq_of_complex_lem_6]
  set m := (w y - (P.eval 0).re) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have h_step_3241 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image (by fun_prop)
  have h_step_47296 : (fun ζ : ℂ => y + ζ • v) '' closedBall 0 1 ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hD ζ hζ
  obtain ⟨δ0, aux_sym_6035, h_step_38918⟩ := h_step_3241.exists_thickening_subset_open h_step_54887 h_step_47296
  set G : AuxStruct22 n → ℝ := fun z => (P.eval (L z - L y)).re with hG
  have h_step_32086 : Continuous G := Complex.continuous_re.comp (P.continuous.comp (by fun_prop))
  have h_step_33499 : UpperSemicontinuousOn (fun z => w z + -G z) Ω :=
    hw.1.add h_step_32086.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨u, hu, h_step_41113⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 h_step_33499 m
  have h_step_10688 : IsCompact ((fun ζ : ℂ => y + ζ • v) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image (by fun_prop)
  have h_step_35719 : (fun ζ : ℂ => y + ζ • v) '' sphere 0 1 ⊆ Ω ∩ u := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [← h_step_41113]
    refine ⟨hD ζ (sphere_subset_closedBall hζ), ?_⟩
    have h_step_50794 : L (y + ζ • v) - L y = ζ := by simp [h_step_55136]
    show w _ + -G _ < m
    simp only [hG, h_step_50794]
    linarith [hP ζ hζ]
  obtain ⟨h_step_52365, hδ1, h_step_1020⟩ := h_step_10688.exists_thickening_subset_open (h_step_54887.inter hu) h_step_35719
  set η := min δ0 h_step_52365 / 2 with h_step_55017
  have h_step_25833 : 0 < η := by rw [h_step_55017]; exact half_pos (lt_min aux_sym_6035 hδ1)
  have h_step_18327 : η < δ0 := by rw [h_step_55017]; linarith [min_le_left δ0 h_step_52365]
  have h_step_49847 : η < h_step_52365 := by rw [h_step_55017]; linarith [min_le_right δ0 h_step_52365]
  set K := {z : AuxStruct22 n | ‖L z - L y‖ ≤ 1 ∧ ‖T z - T y‖ ≤ η} with h_step_23840
  have h_step_15471 : y ∈ K := by simp [h_step_23840, h_step_25833.le]
  have h_step_5514 : K ⊆ Ω := by
    intro z hz
    apply h_step_38918
    rw [mem_thickening_iff]
    exact ⟨y + (L z - L y) • v, ⟨L z - L y, by simpa using hz.1, rfl⟩, by rw [hdist]; linarith [hz.2]⟩
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · show IsClosed ({z : AuxStruct22 n | ‖L z - L y‖ ≤ 1} ∩ {z : AuxStruct22 n | ‖T z - T y‖ ≤ η})
      exact (isClosed_le (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
    · refine (isBounded_closedBall (x := y) (r := ‖v‖ + η)).subset fun z hz => ?_
      rw [mem_closedBall, dist_eq_norm, hsub z]
      calc ‖(L z - L y) • v + (T z - T y)‖ ≤ ‖L z - L y‖ * ‖v‖ + ‖T z - T y‖ :=
            (norm_add_le _ _).trans (by rw [norm_smul])
        _ ≤ 1 * ‖v‖ + η := by gcongr; exacts [hz.1, hz.2]
        _ = ‖v‖ + η := by ring
  obtain ⟨q, h_step_26473, hq⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, h_step_15471⟩ hKc (hw.1.mono h_step_5514)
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
  have h_step_37854 : 0 ≤ A := by rw [hA]; positivity
  have h_step_15350 : A * η ^ 2 = |w q| + |R| + m := by rw [hA]; field_simp
  set f2 : AuxStruct22 n → ℝ := fun z => aux_sym_1914 (Lp z - Lp y) with hf2
  set aux_sym_2616 : AuxStruct22 n → ℝ := fun z => aux_sym_1914 (T z - T y) with h_step_39363
  set ψ : AuxStruct22 n → ℝ := fun z => G z + -ε * f2 z + A * aux_sym_2616 z + ε with hψ
  have hPs : ContDiff ℝ ∞ (fun c : ℂ => P.eval c) := (P.differentiable.contDiff).restrict_scalars ℝ
  have h_step_22058 : ContDiff ℝ ∞ G := by
    have h1 : ContDiff ℝ ∞ (fun z : AuxStruct22 n => L z - L y) :=
      (L.restrictScalars ℝ).contDiff.sub contDiff_const
    exact reCLM.contDiff.comp (hPs.comp h1)
  have h_step_33628 : ContDiff ℝ ∞ f2 := aux_lem_2878.comp ((Lp.restrictScalars ℝ).contDiff.sub contDiff_const)
  have h_step_53773 : ContDiff ℝ ∞ aux_sym_2616 := aux_lem_2878.comp ((T.restrictScalars ℝ).contDiff.sub contDiff_const)
  have hψs : ContDiff ℝ ∞ ψ := ((h_step_22058.add (contDiff_const.mul h_step_33628)).add (contDiff_const.mul h_step_53773)).add
    contDiff_const
  have h_step_2902 : ∀ p, aux_sym_3547 ψ p v = -ε := by
    intro p
    have two : ∀ f : AuxStruct22 n → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun f hf => hf.of_le aux_le_lem_10253
    have h_step_41509 : aux_sym_3547 G p v = 0 := by
      have hga : AnalyticAt ℂ ((fun c => P.eval c) ∘ fun z : AuxStruct22 n => L z - L y) p :=
        (P.differentiable.analyticAt _).comp ((L.analyticAt p).sub analyticAt_const)
      have := hL.2.1 (AuxStruct22 n) ℂ (fun c : ℂ => c.re) (fun z => P.eval (L z - L y)) p v
        (reCLM.contDiff.contDiffAt.of_le aux_le_lem_10253 |>.congr_of_eventuallyEq
          (Eventually.of_forall fun c => (reCLM_apply c))) hga
      rw [complex_eq_zero_lem_5] at this
      exact this
    have h_step_44121 : aux_sym_3547 f2 p v = 1 := by
      change aux_sym_3547 (aux_sym_1914 ∘ fun z => Lp z - Lp y) p v = 1
      have hga : AnalyticAt ℂ (fun z : AuxStruct22 n => Lp z - Lp y) p := (Lp.analyticAt p).sub analyticAt_const
      have := hL.2.1 (AuxStruct22 n) (AuxStruct22 1) aux_sym_1914 (fun z => Lp z - Lp y) p v
        ((aux_lem_2878.of_le aux_le_lem_10253).contDiffAt) hga
      have hd : fderiv ℂ (fun z : AuxStruct22 n => Lp z - Lp y) p v = fun _ => 1 := by
        rw [fderiv_sub_const, Lp.fderiv]
        funext i
        simp [h_step_50817, h_step_55136]
      rw [hd, (hL.2.2.2 1 _ _).1, norm_eq_of_complex_lem_6] at this
      simpa using this
    have h_step_33632 : aux_sym_3547 aux_sym_2616 p v = 0 := by
      change aux_sym_3547 (aux_sym_1914 ∘ fun z => T z - T y) p v = 0
      have hga : AnalyticAt ℂ (fun z : AuxStruct22 n => T z - T y) p := (T.analyticAt p).sub analyticAt_const
      have := hL.2.1 (AuxStruct22 n) (AuxStruct22 n) aux_sym_1914 (fun z => T z - T y) p v
        ((two _ aux_lem_2878).contDiffAt) hga
      have hd : fderiv ℂ (fun z : AuxStruct22 n => T z - T y) p v = 0 := by
        rw [fderiv_sub_const, T.fderiv, h_step_52567]
      rw [hd, (hL.2.2.2 n _ _).1] at this
      simpa [aux_sym_1914] using this
    rw [hψ, aux_eq_lem_15146, aux_eq_lem_15540 (two _ (h_step_22058.add (contDiff_const.mul h_step_33628))) (two _ (contDiff_const.mul h_step_53773)),
      aux_eq_lem_15540 (two _ h_step_22058) (two _ (contDiff_const.mul h_step_33628)), aux_eq_lem_3933 (two _ h_step_33628),
      aux_eq_lem_3933 (two _ h_step_53773), h_step_41509, h_step_44121, h_step_33632]
    ring
  have h_step_41403 : (w - ψ) = fun z => w z + -ψ z := funext fun z => by simp [sub_eq_add_neg]
  have h_step_19353 : UpperSemicontinuousOn (fun z => w z + -ψ z) K :=
    (hw.1.mono h_step_5514).add hψs.continuous.neg.continuousOn.upperSemicontinuousOn
  obtain ⟨p, h_step_48447, hp⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨y, h_step_15471⟩ hKc h_step_19353
  have h_step_41890 : ψ y = (P.eval 0).re + ε := by simp [hψ, hG, hf2, h_step_39363, aux_sym_1914]
  have hpy : w y + -ψ y ≤ w p + -ψ p := isMaxOn_iff.1 hp y h_step_15471
  have h_step_33 : G p + -ε * ‖L p - L y‖ ^ 2 + A * aux_sym_1914 (T p - T y) + ε = ψ p := by simp [hψ, hf2, h_step_39363, hLp]
  have h_step_40844 := aux_sym_6697 (T p - T y)
  have hζ1 : ‖L p - L y‖ < 1 := by
    refine lt_of_le_of_ne h_step_48447.1 fun heq => ?_
    have hpV : p ∈ Ω ∩ u := by
      apply h_step_1020
      rw [mem_thickening_iff]
      exact ⟨y + (L p - L y) • v, ⟨L p - L y, by simpa using heq, rfl⟩, by rw [hdist]; linarith [h_step_48447.2]⟩
    have hlt' : w p + -G p < m := by
      have : p ∈ Ω ∩ (fun z => w z + -G z) ⁻¹' Iio m := by rw [h_step_41113]; exact hpV
      exact this.2
    rw [heq, one_pow, mul_one] at h_step_33
    have h_step_256 := mul_nonneg h_step_37854 h_step_40844
    linarith
  have aux_sym_9572 : ‖T p - T y‖ < η := by
    refine lt_of_le_of_ne h_step_48447.2 fun heq => ?_
    have h1 : η ^ 2 ≤ aux_sym_1914 (T p - T y) := heq ▸ norm_le_lem_191 _
    have h2 : A * η ^ 2 ≤ A * aux_sym_1914 (T p - T y) := mul_le_mul_of_nonneg_left h1 h_step_37854
    have h3 : ‖L p - L y‖ ^ 2 ≤ 1 := by
      have := h_step_48447.1
      nlinarith [norm_nonneg (L p - L y)]
    have h4 := hGK p h_step_48447
    have h5 : w p ≤ w q := isMaxOn_iff.1 hq p h_step_48447
    have aux_sym_10106 := le_abs_self (w q)
    have h7 := le_abs_self R
    have h_step_21241 : ε * ‖L p - L y‖ ^ 2 ≤ ε * 1 := mul_le_mul_of_nonneg_left h3 (by rw [hε]; linarith)
    rw [neg_mul] at h_step_33
    linarith
  have h_step_21385 : K ∈ 𝓝 p := by
    have hUo : IsOpen ({z : AuxStruct22 n | ‖L z - L y‖ < 1} ∩ {z : AuxStruct22 n | ‖T z - T y‖ < η}) :=
      (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const)
    exact Filter.mem_of_superset (hUo.mem_nhds ⟨hζ1, aux_sym_9572⟩) fun z hz => ⟨hz.1.le, hz.2.le⟩
  have hloc : IsLocalMax (w - ψ) p := by rw [h_step_41403]; exact hp.isLocalMax h_step_21385
  have := ht p (h_step_5514 h_step_48447) ψ hψs hloc v
  rw [h_step_2902 p] at this
  linarith

end aux_sym_5167.AuxNs5459.MeasurePolyNs
