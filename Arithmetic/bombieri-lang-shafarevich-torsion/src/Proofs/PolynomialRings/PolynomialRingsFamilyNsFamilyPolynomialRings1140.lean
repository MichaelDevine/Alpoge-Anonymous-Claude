import Proofs.ConvexMeasure.ConvexMeasureNs1942ConvexMeasureEq

noncomputable section

open Set Filter Topology intervalIntegral MeasureTheory

namespace Arithmetic2.Hyperbolic.Log2.PolynomialRingsFamilyNs

variable {N R : ℕ}

private def polynomialRingsDef_1140 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩

private def polynomialRingsDef_952 (X : Space2 N × Space2 R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))) (p : Space2 N × Space2 R) : Space2 N :=
  fun l => X p l polynomialRingsDef_1140

private def contDef_16 : (Fin N → C(Icc (0 : ℝ) 1, ℂ)) →L[ℂ] Space2 N :=
  ContinuousLinearMap.pi fun l => (ContinuousMap.evalCLM (R := ℂ) polynomialRingsDef_1140).comp (ContinuousLinearMap.proj l)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1078 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (z : Space2 N) (a : ℂ) (c : Space2 R) :
    schemes_curves_prop_lem_8 F z (a • c) = a • schemes_curves_prop_lem_8 F z c := by
  funext l
  simp [schemes_curves_prop_lem_8, Finset.mul_sum, mul_assoc]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_758 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (c : Space2 R) :
    Continuous fun z : Space2 N => schemes_curves_prop_lem_8 F z c :=
  continuous_pi fun l => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (MvPolynomial.continuous_eval (F i l))

private theorem mvpoly_poly_norm_le_lem {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) : a * b ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩

section Family

variable {F : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {T ρ : ℝ}
  {X : Space2 N × Space2 R → (Fin N → C(Icc (0 : ℝ) 1, ℂ))}

private theorem polynomial_rings_prop_of_norm_lem_14
    (hX : ∀ (y : Space2 N) (c : Space2 R), ‖y‖ < T → ‖c‖ < ρ →
      ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c)) (Metric.ball 0 (T + 1)))
    {y : Space2 N} {w : Space2 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (l : Fin N) :
    X (y, (s : ℂ) • w) l polynomialRingsDef_1140 = X (y, w) l ⟨s, hs⟩ := by
  obtain ⟨hfix, hnorm, -, -⟩ := hX y w hy hw
  generalize h_step_hyp_6264 : X (y, w) = x at hfix hnorm ⊢
  let sc : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1) :=
    ⟨fun τ => ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mvpoly_poly_norm_le_lem hs τ.2).2⟩,
      (continuous_const.mul continuous_subtype_val).subtype_mk _⟩
  let z : Fin N → C(Icc (0 : ℝ) 1, ℂ) := fun m => (x m).comp sc
  have hT : 0 ≤ T + 1 := (norm_nonneg _).trans hnorm.le
  have hz : ‖z‖ ≤ T + 1 := by
    refine (pi_norm_le_iff_of_nonneg hT).2 fun m => (ContinuousMap.norm_le _ hT).2 fun τ => ?_
    exact (ContinuousMap.norm_coe_le_norm (x m) (sc τ)).trans ((norm_le_pi_norm x m).trans hnorm.le)
  have h_step_hyp_14074 : ‖(s : ℂ) • w‖ < ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs.2) hw
  have hfz : ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, (s : ℂ) • w) z = z := by
    funext m
    ext τ
    rw [ConvexMeasureNs1942.integral_eq_of_mvpoly_poly_lem]
    have h_step_hyp_61810 : z m τ = x m ⟨s * τ, mul_nonneg hs.1 τ.2.1, (mvpoly_poly_norm_le_lem hs τ.2).2⟩ := rfl
    rw [h_step_hyp_61810, ← hfix, ConvexMeasureNs1942.integral_eq_of_mvpoly_poly_lem]
    congr 1
    simp only
    have key := smul_integral_comp_mul_left (a := 0) (b := (τ : ℝ))
      (f := fun u => schemes_curves_prop_lem_8 F (fun m => x m (projIcc 0 1 zero_le_one u)) w m) s
    rw [mul_zero] at key
    rw [← key, ← intervalIntegral.integral_smul]
    refine integral_congr fun σ hσ => ?_
    rw [uIcc_of_le τ.2.1] at hσ
    have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans τ.2.2⟩
    have h_step_hyp_36098 : s * σ ∈ Icc (0 : ℝ) 1 := mvpoly_poly_norm_le_lem hs hσ1
    have matrix_linear_exists_lem_288 : (fun m => z m (projIcc 0 1 zero_le_one σ)) = fun m => x m (projIcc 0 1 zero_le_one (s * σ)) := by
      funext m
      rw [projIcc_of_mem _ hσ1, projIcc_of_mem _ h_step_hyp_36098]
      rfl
    simp only [matrix_linear_exists_lem_288, polynomial_rings_eq_of_mvpoly_poly_lem_1078, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  have := (hX y _ hy h_step_hyp_14074).2.2.1 z hz hfz
  rw [← this]
  show x l (sc polynomialRingsDef_1140) = x l ⟨s, hs⟩
  congr 1
  exact Subtype.ext (mul_one s)

private theorem polynomial_rings_prop_of_norm_lem
    (hX : ∀ (y : Space2 N) (c : Space2 R), ‖y‖ < T → ‖c‖ < ρ →
      ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c)) (Metric.ball 0 (T + 1)))
    {y : Space2 N} {w : Space2 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    polynomialRingsDef_952 X (y, (s : ℂ) • w) = fun l => X (y, w) l (projIcc 0 1 zero_le_one s) := by
  funext l
  rw [projIcc_of_mem _ hs]
  exact polynomial_rings_prop_of_norm_lem_14 hX hy hw s hs l

private theorem has_deriv_prop_of_norm_lem
    (hX : ∀ (y : Space2 N) (c : Space2 R), ‖y‖ < T → ‖c‖ < ρ →
      ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c)) (Metric.ball 0 (T + 1)))
    {y : Space2 N} {w : Space2 R} (hy : ‖y‖ < T) (hw : ‖w‖ < ρ) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ => polynomialRingsDef_952 X (y, (s : ℂ) • w)) (schemes_curves_prop_lem_8 F (polynomialRingsDef_952 X (y, (s₀ : ℂ) • w)) w) s₀ := by
  obtain ⟨hfix, -, -, -⟩ := hX y w hy hw
  let f : Fin N → ℝ → ℂ := fun l u => schemes_curves_prop_lem_8 F (fun m => X (y, w) m (projIcc 0 1 zero_le_one u)) w l
  have hf : ∀ l, Continuous (f l) := fun l =>
    (continuous_apply l).comp ((polynomial_rings_eq_of_mvpoly_poly_lem_758 F w).comp
      (continuous_pi fun m => (X (y, w) m).continuous.comp continuous_projIcc))
  have heq : (fun s : ℝ => polynomialRingsDef_952 X (y, (s : ℂ) • w)) =ᶠ[𝓝 s₀] fun s => fun l => y l + ∫ u in (0 : ℝ)..s, f l u := by
    filter_upwards [Ioo_mem_nhds hs₀.1 hs₀.2] with s hs
    rw [polynomial_rings_prop_of_norm_lem hX hy hw s (Ioo_subset_Icc_self hs)]
    funext l
    rw [← hfix, ConvexMeasureNs1942.integral_eq_of_mvpoly_poly_lem, projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
  have hd : HasDerivAt (fun s : ℝ => fun l => y l + ∫ u in (0 : ℝ)..s, f l u) (fun l => f l s₀) s₀ :=
    hasDerivAt_pi.2 fun l => ((hf l).integral_hasStrictDerivAt 0 s₀).hasDerivAt.const_add (y l)
  have zmodDef_48 : (fun l => f l s₀) = schemes_curves_prop_lem_8 F (polynomialRingsDef_952 X (y, (s₀ : ℂ) • w)) w := by
    rw [polynomial_rings_prop_of_norm_lem hX hy hw s₀ (Ioo_subset_Icc_self hs₀)]
  rw [← zmodDef_48]
  exact hd.congr_of_eventuallyEq heq

end Family

theorem polynomial_rings_prop_of_mvpoly_poly_lem_38 (F : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (T ρ : ℝ) (hρ : 0 < ρ)
    (X : Space2 N × Space2 R → (Fin N → C(Set.Icc (0 : ℝ) 1, ℂ)))
    (hX : ∀ (y : Space2 N) (c : Space2 R), ‖y‖ < T → ‖c‖ < ρ →
      ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) (X (y, c)) = X (y, c) ∧ ‖X (y, c)‖ < T + 1 ∧
      (∀ x, ‖x‖ ≤ T + 1 → ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c) x = x → x = X (y, c)) ∧
      LipschitzOnWith (1 / 2) (ConvexMeasureNs1942.mvpolyPolyDef_962 F (y, c)) (Metric.ball 0 (T + 1)))
    (han : ∀ (y : Space2 N) (c : Space2 R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ X (y, c)) :
    (∀ y : Space2 N, ‖y‖ < T → (fun l => X (y, 0) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) = y) ∧
    ∀ (y : Space2 N) (c : Space2 R) (t : ℂ), ‖y‖ < T → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => fun l => X (y, s • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩)
        (schemes_curves_prop_lem_8 F (fun l => X (y, t • c) l ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) c) t := by
  have hE : ∀ (y : Space2 N) (c : Space2 R), ‖y‖ < T → ‖c‖ < ρ → AnalyticAt ℂ (polynomialRingsDef_952 X) (y, c) := fun y c hy hc =>
    (contDef_16.analyticAt _).comp (han y c hy hc)
  refine ⟨fun y hy => ?_, fun y c t hy htc => ?_⟩
  · have h0 : ‖(0 : Space2 R)‖ < ρ := by simpa using hρ
    funext l
    obtain ⟨hfix, -⟩ := hX y 0 hy h0
    rw [← hfix, ConvexMeasureNs1942.integral_eq_of_mvpoly_poly_lem]
    simp [schemes_curves_prop_lem_8]
  have hchain : ∀ t : ℂ, ‖t • c‖ < ρ →
      HasDerivAt (fun s : ℂ => polynomialRingsDef_952 X (y, s • c)) (fderiv ℂ (polynomialRingsDef_952 X) (y, t • c) (0, c)) t := by
    intro t ht
    have core_arithmetic_prop_lem_2620 : HasDerivAt (fun s : ℂ => (y, s • c)) ((0 : Space2 N), c) t := by
      simpa using (hasDerivAt_const t y).prodMk ((hasDerivAt_id t).smul_const c)
    exact (hE y _ hy ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t core_arithmetic_prop_lem_2620
  have h_step_hyp_38678 : ∀ w : Space2 R, ‖w‖ < ρ → ∀ s₀ ∈ Ioo (0 : ℝ) 1,
      fderiv ℂ (polynomialRingsDef_952 X) (y, (s₀ : ℂ) • w) (0, w) = schemes_curves_prop_lem_8 F (polynomialRingsDef_952 X (y, (s₀ : ℂ) • w)) w := by
    intro w hw s₀ hs₀
    have h_step_hyp_14074 : ‖(s₀ : ℂ) • w‖ < ρ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hs₀.2.le) hw
    have core_arithmetic_prop_lem_2620 : HasDerivAt (fun s : ℝ => (y, (s : ℂ) • w)) ((0 : Space2 N), w) s₀ := by
      simpa using (hasDerivAt_const s₀ y).prodMk (((hasDerivAt_id s₀).ofReal_comp).smul_const w)
    have h1 := ((hE y _ hy h_step_hyp_14074).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s₀ core_arithmetic_prop_lem_2620
    exact h1.unique (has_deriv_prop_of_norm_lem hX hy hw hs₀)
  have coeff_ne_zero_of_val_lem : ∀ t : ℂ, t ≠ 0 → ‖t • c‖ < ρ / 2 →
      HasDerivAt (fun s : ℂ => polynomialRingsDef_952 X (y, s • c)) (schemes_curves_prop_lem_8 F (polynomialRingsDef_952 X (y, t • c)) c) t := by
    intro t ht htc
    have h_step_hyp_58458 : ‖t • c‖ < ρ := htc.trans (half_lt_self hρ)
    refine (hchain t h_step_hyp_58458).congr_deriv ?_
    have hw : ‖((2 : ℂ) * t) • c‖ < ρ := by
      rw [← smul_smul, norm_smul]
      norm_num
      linarith
    have h_le_hyp_1738 : (((1 / 2 : ℝ) : ℂ)) • (((2 : ℂ) * t) • c) = t • c := by
      rw [smul_smul]; congr 1; push_cast; ring
    have h := h_step_hyp_38678 _ hw (1 / 2) ⟨by norm_num, by norm_num⟩
    rw [h_le_hyp_1738, polynomial_rings_eq_of_mvpoly_poly_lem_1078] at h
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ((0 : Space2 N), ((2 : ℂ) * t) • c) = ((2 : ℂ) * t) • ((0 : Space2 N), c) := by simp
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, map_smul] at h
    exact smul_right_injective _ (mul_ne_zero two_ne_zero ht) h
  by_cases ht : t = 0
  · subst ht
    set G := fun s : ℂ => polynomialRingsDef_952 X (y, s • c) with hG
    have h_step_hyp_32024 : ‖(0 : ℂ) • c‖ < ρ := by simpa using hρ
    have h_mem_hyp_530 : AnalyticAt ℂ G 0 := by
      have core_arithmetic_prop_lem_2620 : AnalyticAt ℂ (fun s : ℂ => (y, s • c)) 0 :=
        analyticAt_const.prod (analyticAt_id.smul analyticAt_const)
      have hcomp : G = polynomialRingsDef_952 X ∘ fun s : ℂ => (y, s • c) := rfl
      rw [hcomp]
      exact (hE y _ hy h_step_hyp_32024).comp_of_eq core_arithmetic_prop_lem_2620 (by simp)
    have h_tendsto_hyp_38 : Tendsto (deriv G) (𝓝[≠] 0) (𝓝 (deriv G 0)) :=
      h_mem_hyp_530.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_tendsto_hyp_84 : Tendsto (fun s => schemes_curves_prop_lem_8 F (G s) c) (𝓝[≠] 0) (𝓝 (schemes_curves_prop_lem_8 F (G 0) c)) :=
      ((polynomial_rings_eq_of_mvpoly_poly_lem_758 F c).continuousAt.comp h_mem_hyp_530.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    have h_step_hyp_47216 : ∀ᶠ s : ℂ in 𝓝 0, ‖s • c‖ < ρ / 2 := by
      have hcont : Continuous fun s : ℂ => ‖s • c‖ := (continuous_id.smul continuous_const).norm
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hρ))
    have heq : deriv G =ᶠ[𝓝[≠] 0] fun s => schemes_curves_prop_lem_8 F (G s) c := by
      filter_upwards [nhdsWithin_le_nhds h_step_hyp_47216, self_mem_nhdsWithin] with s hs hs0
      exact (coeff_ne_zero_of_val_lem s hs0 hs).deriv
    have hD : deriv G 0 = schemes_curves_prop_lem_8 F (G 0) c := tendsto_nhds_unique (h_tendsto_hyp_38.congr' heq) h_tendsto_hyp_84
    have := hchain 0 h_step_hyp_32024
    rw [this.deriv.symm.trans hD] at this
    exact this
  · exact coeff_ne_zero_of_val_lem t ht htc

end Arithmetic2.Hyperbolic.Log2.PolynomialRingsFamilyNs
