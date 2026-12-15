import Proofs.CoreArithmetic.WittSubspaceNs138CoreArithmeticEqPart2

noncomputable section

open Set Filter Topology Metric Complex

namespace Arithmetic2.MilnorWood.WittSubspaceNs138
open Hyperbolic (Space2)
open MatrixLinearNs110

variable {n : ℕ}

private def complexAnalyticDef_82 (S : Fin n → Prop) [DecidablePred S] (w : Space2 n) : Space2 n :=
  fun i => if S i then exp (w i) else w i

private def complexAnalyticDef_12 (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : Space2 n) : Space2 n :=
  fun i => if S i then w i + 2 * Real.pi * I * k i else w i

private lemma complex_analytic_eq_lem_918 (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) (w : Space2 n) :
    complexAnalyticDef_82 S (complexAnalyticDef_12 S k w) = complexAnalyticDef_82 S w := by
  funext i
  by_cases h : S i
  · simp only [complexAnalyticDef_82, complexAnalyticDef_12, h, ↓reduceIte]
    rw [Complex.exp_add, show 2 * (Real.pi : ℂ) * I * (k i : ℂ) = (k i : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  · simp [complexAnalyticDef_82, complexAnalyticDef_12, h]

private lemma cont_prop_lem (S : Fin n → Prop) [DecidablePred S] (k : Fin n → ℕ) :
    Continuous (complexAnalyticDef_12 S k) := by
  refine continuous_pi fun i => ?_
  by_cases h : S i
  · simp only [complexAnalyticDef_12, h, ↓reduceIte]; fun_prop
  · simp only [complexAnalyticDef_12, h, ↓reduceIte]; fun_prop

private lemma complex_analytic_eq_lem_664 (S : Fin n → Prop) [DecidablePred S] (w v : Space2 n) :
    AnalyticAt ℂ (fun s : ℂ => complexAnalyticDef_82 S (w + s • v)) 0 := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  by_cases h : S i
  · simp only [complexAnalyticDef_82, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop
  · simp only [complexAnalyticDef_82, h, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop

private lemma analytic_prop_lem_4 (S : Fin n → Prop) [DecidablePred S] :
    AnalyticOnNhd ℂ (complexAnalyticDef_82 S) univ := by
  intro x _
  refine analyticAt_pi_iff.mpr fun i => ?_
  have hp : AnalyticAt ℂ (fun w : Space2 n => w i) x := (ContinuousLinearMap.proj (R := ℂ) i).analyticAt x
  by_cases h : S i
  · simp only [complexAnalyticDef_82, h, ↓reduceIte]
    exact analyticAt_cexp.comp hp
  · simp only [complexAnalyticDef_82, h, ↓reduceIte]
    exact hp

private lemma convex_prop_lem (S : Fin n → Prop) [DecidablePred S] (h_step_hyp_11688 : Space2 n) (ρ : ℝ)
    (h : ∀ i, S i → h_step_hyp_11688 i = 0) : Convex ℝ (complexAnalyticDef_82 S ⁻¹' ball h_step_hyp_11688 ρ) := by
  rcases le_or_gt ρ 0 with hρ | hρ
  · rw [ball_eq_empty.mpr hρ, preimage_empty]; exact convex_empty
  intro x hx y hy a b ha hb hab
  simp only [mem_preimage, mem_ball, dist_pi_lt_iff hρ] at hx hy ⊢
  intro i
  have hxi := hx i
  have hyi := hy i
  by_cases hS : S i
  · simp only [complexAnalyticDef_82, hS, ↓reduceIte, h i hS, dist_zero_right, Complex.norm_exp, Pi.add_apply, Pi.smul_apply,
      Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hxi hyi ⊢
    rw [← Real.lt_log_iff_exp_lt hρ] at hxi hyi ⊢
    calc a * (x i).re + b * (y i).re < a * Real.log ρ + b * Real.log ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi ha')
              (mul_le_mul_of_nonneg_left hyi.le hb)
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi
      _ = Real.log ρ := by rw [← add_mul, hab, one_mul]
  · simp only [complexAnalyticDef_82, hS, ↓reduceIte, Pi.add_apply, Pi.smul_apply, dist_eq_norm] at hxi hyi ⊢
    have : a • x i + b • y i - h_step_hyp_11688 i = a • (x i - h_step_hyp_11688 i) + b • (y i - h_step_hyp_11688 i) := by
      conv_lhs => rw [show h_step_hyp_11688 i = a • h_step_hyp_11688 i + b • h_step_hyp_11688 i by rw [← add_smul, hab, one_smul]]
      rw [smul_sub, smul_sub]; abel
    rw [this]
    calc ‖a • (x i - h_step_hyp_11688 i) + b • (y i - h_step_hyp_11688 i)‖ ≤ a * ‖x i - h_step_hyp_11688 i‖ + b * ‖y i - h_step_hyp_11688 i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < ρ := by
          rcases ha.lt_or_eq with ha' | ha'
          · nlinarith [mul_lt_mul_of_pos_left hxi ha', mul_le_mul_of_nonneg_left hyi.le hb]
          · subst ha'
            have hb' : b = 1 := by linarith
            subst hb'; simpa using hyi

private lemma complex_analytic_prop_of_cont_lem_2 {X Z G A : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace A] [Group G]
    [MulAction G Z] {π : Z → X} (hπ : Order.MatrixLinearNs54 G π univ) {s : Set A} (hs : IsPreconnected s) {f g : A → Z}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hfg : ∀ a ∈ s, π (f a) = π (g a)) {a₀ : A} (ha₀ : a₀ ∈ s)
    (he : f a₀ = g a₀) : EqOn f g s := by
  have hcov : IsCoveringMap π := fun x => hπ.covering x (mem_univ x)
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have := hcov.eq_of_comp_eq (g₁ := s.domRestrict f) (g₂ := s.domRestrict g) hf.domRestrict hg.domRestrict
    (funext fun a => hfg a a.2) ⟨a₀, ha₀⟩ he
  intro a ha
  exact congrFun this ⟨a, ha⟩

private lemma deg_lt_of_det_lem {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), f s ≠ 0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), f s = s ^ analyticOrderNatAt f 0 * u s := by
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro ht
    rw [analyticOrderAt_eq_top] at ht
    have := (h.and (nhdsWithin_le_nhds ht)).exists
    obtain ⟨s, hs, hs'⟩ := this
    exact hs hs'
  obtain ⟨u, hu, hu0, hfu⟩ := (hf.analyticOrderAt_eq_natCast).1 (Nat.cast_analyticOrderNatAt htop).symm
  exact ⟨u, hu, hu0, hfu.mono fun s hs => by simpa [smul_eq_mul] using hs⟩

private lemma analytic_order_cont_eq_lem (S : Fin n → Prop) [DecidablePred S] (ζ : ℂ → Space2 n) (hζ : AnalyticAt ℂ ζ 0)
    (hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ w : ℝ → Space2 n, Continuous w ∧
      (∀ θ, complexAnalyticDef_82 S (w θ) = ζ (circleMap 0 r θ)) ∧
        w (2 * Real.pi) = complexAnalyticDef_12 S (fun i => analyticOrderNatAt (fun s => ζ s i) 0) (w 0) := by
  set k : Fin n → ℕ := fun i => analyticOrderNatAt (fun s => ζ s i) 0 with hk
  have h_step_hyp_44300 : ∀ i, AnalyticAt ℂ (fun s => ζ s i) 0 := analyticAt_pi_iff.1 hζ
  have hex : ∀ i, ∃ u : ℂ → ℂ, S i → AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), ζ s i = s ^ k i * u s := by
    intro i
    by_cases hi : S i
    · obtain ⟨u, h1, h2, h3⟩ := deg_lt_of_det_lem (h_step_hyp_44300 i) (hS i hi)
      exact ⟨u, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨fun _ => 1, fun h => absurd h hi⟩
  choose u hu using hex
  have h_step_hyp_47996 : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt ζ s ∧ ∀ i, S i →
      (ζ s i = s ^ k i * u i s ∧ ContinuousAt (u i) s ∧ u i s / u i 0 ∈ slitPlane) := by
    refine (hζ.eventually_analyticAt.mono fun s hs => hs.continuousAt).and ?_
    rw [eventually_all]
    intro i
    by_cases hi : S i
    · obtain ⟨h1, h2, h3⟩ := hu i hi
      have h_mem_hyp_1360 : ∀ᶠ s in 𝓝 (0 : ℂ), u i s / u i 0 ∈ slitPlane := by
        have ht : Tendsto (fun s => u i s / u i 0) (𝓝 0) (𝓝 (u i 0 / u i 0)) :=
          h1.continuousAt.tendsto.div_const _
        rw [div_self h2] at ht
        exact ht (isOpen_slitPlane.mem_nhds one_mem_slitPlane)
      filter_upwards [h3, h1.eventually_analyticAt, h_mem_hyp_1360] with s hs1 det_eq_lem_132 h_le_hyp_13608 _
      exact ⟨hs1, det_eq_lem_132.continuousAt, h_le_hyp_13608⟩
    · exact Eventually.of_forall fun s h => absurd h hi
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff.1 h_step_hyp_47996
  filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
  have hmem : ∀ θ : ℝ, dist (circleMap 0 r θ) 0 < r₁ := by
    intro θ
    rw [dist_zero_right, norm_circleMap_zero, abs_of_pos hr.1]
    exact hr.2
  have matrix_linear_exists_lem_288 := fun θ => hball (hmem θ)
  refine ⟨fun θ i => if S i then (k i : ℂ) * ((Real.log r : ℂ) + θ * I) +
      (log (u i 0) + log (u i (circleMap 0 r θ) / u i 0)) else ζ (circleMap 0 r θ) i, ?_, ?_, ?_⟩
  · refine continuous_pi fun i => ?_
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      refine (show Continuous fun θ : ℝ => (k i : ℂ) * ((Real.log r : ℂ) + θ * I) by fun_prop).continuousAt.add ?_
      refine continuousAt_const.add (ContinuousAt.clog ?_ ((matrix_linear_exists_lem_288 θ).2 i hi).2.2)
      exact (((matrix_linear_exists_lem_288 θ).2 i hi).2.1.comp (continuous_circleMap 0 r).continuousAt).div_const _
    · simp only [hi, ↓reduceIte]
      refine continuous_iff_continuousAt.2 fun θ => ?_
      exact (continuous_apply i).continuousAt.comp ((matrix_linear_exists_lem_288 θ).1.comp (continuous_circleMap 0 r).continuousAt)
  · intro θ
    funext i
    simp only [complexAnalyticDef_82]
    by_cases hi : S i
    · simp only [hi, ↓reduceIte]
      obtain ⟨h1, -, h3⟩ := (matrix_linear_exists_lem_288 θ).2 i hi
      have hu0 : u i 0 ≠ 0 := (hu i hi).2.1
      rw [h1, exp_add, exp_add, exp_log hu0, exp_log (slitPlane_ne_zero h3), exp_nat_mul, exp_add,
        ← ofReal_exp, Real.exp_log hr.1, circleMap, zero_add]
      field_simp
    · simp [hi]
  · funext i
    simp only [complexAnalyticDef_12]
    have hper : circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 := by
      simpa using periodic_circleMap 0 r 0
    by_cases hi : S i
    · simp only [hi, ↓reduceIte, hper]
      push_cast
      ring
    · simp only [hi, ↓reduceIte, hper]

private lemma complex_analytic_eventually_lem_40 {p : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), p s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ, p (circleMap 0 r θ) := by
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ
  refine hp ?_ (circleMap_ne_center hr.1.ne')
  simpa [abs_of_pos hr.1] using hr.2

theorem complex_analytic_eq_lem_980 : IsCoreArithmeticEqPred572 := by
  intro val_fld_994 val_fld_6364 n X _ U A T θ a hU hT hθ hA h_step_hyp_11688 h_norm_hyp_150
  classical
  obtain ⟨h_step_hyp_7510, hr, h_exists_hyp_148⟩ := hT
  obtain ⟨ρ₁, h_le_hyp_12318, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds h_norm_hyp_150)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ ρ < ρ₁ ∧ ∀ i, h_step_hyp_11688 i ≠ 0 → ρ ≤ ‖h_step_hyp_11688 i‖ := by
    have hlt : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ρ₁ := nhdsWithin_le_nhds (eventually_lt_nhds h_le_hyp_12318)
    refine (eventually_mem_nhdsWithin.mono fun ρ (h : 0 < ρ) => h).and (hlt.and ?_)
    exact (eventually_all.2 fun i => by
        by_cases h0 : h_step_hyp_11688 i = 0
        · exact Eventually.of_forall fun _ h => (h h0).elim
        · have hlt' : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < ‖h_step_hyp_11688 i‖ := nhdsWithin_le_nhds (eventually_lt_nhds (norm_pos_iff.2 h0))
          exact hlt'.mono fun _ h _ => h.le)
  obtain ⟨ρ, h_lt_hyp_894, h_le_hyp_10326, h_step_hyp_61674⟩ := matrix_linear_eq_of_mvpoly_poly_lem_12.exists
  let S : Fin n → Prop := fun i => 0 < a i ∧ h_step_hyp_11688 i = 0
  let E := complexAnalyticDef_82 S
  let O := E ⁻¹' ball h_step_hyp_11688 ρ
  let hh : Space2 n → ℂ := fun w => MvPolynomial.eval (E w) T.V.Δ
  let P := {w ∈ O | hh w ≠ 0}
  let x : Space2 n → X := T.ι ∘ E
  have h_closed_hyp_24 : Continuous E := continuousOn_univ.mp (analytic_prop_lem_4 S).continuousOn
  have h_step_hyp_38904 : ∀ w ∈ O, E w ∈ ball T.c (2 * T.r) := fun w hw => hball (ball_subset_ball h_le_hyp_10326.le hw)
  have h_mem_hyp_3862 : ∀ w ∈ P, E w ∈ T.matrix_linear_prop_of_mvpoly_poly_lem_2 := fun w hw => ⟨h_step_hyp_38904 w hw.1, hw.2⟩
  have h_step_hyp_26792 : IsOpen O := isOpen_ball.preimage h_closed_hyp_24
  have h_convex_hyp : Convex ℝ O := convex_prop_lem S h_step_hyp_11688 ρ fun _ hi => hi.2
  have hdiff : DifferentiableOn ℂ hh O :=
    (((AnalyticOnNhd.eval_mvPolynomial T.V.Δ).comp (analytic_prop_lem_4 S) (mapsTo_univ _ _)).mono
      (subset_univ _)).differentiableOn
  have hxc : ContinuousOn x P := h_exists_hyp_148.2.1.comp h_closed_hyp_24.continuousOn h_mem_hyp_3862
  have h_eq_hyp_7388 : ∀ w ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), hh (w + s • v) ≠ 0) →
      AbelianHeightsNs166 A.G A.π (fun s => x (w + s • v)) (· = 1) := by
    intro w hw v core_arithmetic_eq_lem_15176
    have hD : IsConvexMeasureEventuallyPred28 T fun s => E (w + s • v) := by
      refine ⟨complex_analytic_eq_lem_664 S w v, by simpa using h_step_hyp_38904 w hw, ?_⟩
      have h_eq_hyp_4800 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), w + s • v ∈ O := by
        apply nhdsWithin_le_nhds
        have : ContinuousAt (fun s : ℂ => w + s • v) 0 := by fun_prop
        exact this.preimage_mem_nhds (by simpa using h_step_hyp_26792.mem_nhds hw)
      filter_upwards [core_arithmetic_eq_lem_15176, h_eq_hyp_4800] with s hs1 det_eq_lem_132
      exact ⟨h_step_hyp_38904 _ det_eq_lem_132, hs1⟩
    obtain ⟨h_step_hyp_44144, h_step_hyp_30152⟩ := val_fld_6364 n X U T θ a _ hU ⟨h_step_hyp_7510, hr, h_exists_hyp_148⟩ hθ hD
    have witt_subspace_eq_zero_lem_174 : ∀ i, a i * analyticOrderNatAt (fun s : ℂ => E (w + s • v) i) 0 = 0 := by
      intro i
      rcases Nat.eq_zero_or_pos (a i) with ha | ha
      · simp [ha]
      have coeff_ne_zero_of_val_lem : E (w + (0 : ℂ) • v) i ≠ 0 := by
        simp only [zero_smul, add_zero, E, complexAnalyticDef_82]
        split_ifs with hS
        · exact exp_ne_zero _
        · have h_step_hyp_44300 : h_step_hyp_11688 i ≠ 0 := fun h => hS ⟨ha, h⟩
          have hd : dist (E w i) (h_step_hyp_11688 i) < ρ := (dist_le_pi_dist _ _ i).trans_lt (mem_ball.mp hw)
          simp only [E, complexAnalyticDef_82, hS, ↓reduceIte] at hd
          intro h0
          rw [h0, dist_zero_left] at hd
          exact absurd (h_step_hyp_61674 i h_step_hyp_44300) (not_le.2 hd)
      have han : AnalyticAt ℂ (fun s : ℂ => E (w + s • v) i) 0 :=
        analyticAt_pi_iff.mp (complex_analytic_eq_lem_664 S w v) i
      simp [analyticOrderNatAt, han.analyticOrderAt_eq_zero.mpr coeff_ne_zero_of_val_lem]
    have hmono := hA _ _ h_step_hyp_44144 h_step_hyp_30152
    simp only [witt_subspace_eq_zero_lem_174, Nat.cast_zero, Finset.sum_const_zero, neg_zero, iff_true] at hmono
    exact hmono
  obtain ⟨z₀, hz₀⟩ := A.principal.surj (x 0) (mem_univ _)
  obtain ⟨h_step_hyp_24810, hlift⟩ := val_fld_994 n X A.Z A.G A.π x O hh A.principal h_step_hyp_26792 h_convex_hyp hdiff hxc h_eq_hyp_7388
  obtain ⟨τ, h_eq_hyp_2388, -, h_step_hyp_28554⟩ := hlift 0 z₀ hz₀
  have hshift : ∀ k : Fin n → ℕ, ∃ g : A.G, ∀ w ∈ P, τ (complexAnalyticDef_12 S k w) = g • τ w := by
    intro k
    by_cases coeff_ne_zero_of_val_lem : P.Nonempty
    · obtain ⟨w₀, hw₀⟩ := coeff_ne_zero_of_val_lem
      have h_step_hyp_8946 : MapsTo (complexAnalyticDef_12 S k) P P := by
        intro w hw
        simpa [P, O, hh, E, complex_analytic_eq_lem_918] using hw
      obtain ⟨g, hg, -⟩ := A.principal.trans (τ w₀) (τ (complexAnalyticDef_12 S k w₀)) (mem_univ _)
        (by rw [h_step_hyp_28554, h_step_hyp_28554]; simp [x, E, complex_analytic_eq_lem_918])
      refine ⟨g, fun w hw => complex_analytic_prop_of_cont_lem_2 A.principal h_step_hyp_24810 (h_eq_hyp_2388.comp (cont_prop_lem S k).continuousOn h_step_hyp_8946)
        ((A.principal.cont g).comp_continuousOn h_eq_hyp_2388) ?_ hw₀ hg.symm hw⟩
      intro w' _
      simp [h_step_hyp_28554, A.principal.inv, x, E, complex_analytic_eq_lem_918]
    · exact ⟨1, fun w hw => (coeff_ne_zero_of_val_lem ⟨w, hw⟩).elim⟩
  choose g hg using hshift
  refine ⟨ρ, h_lt_hyp_894, fun v => g fun i => v i / a i, ?_⟩
  intro ζ hζ h_step_hyp_59830
  obtain ⟨h_norm_lt_hyp_52, -, h_step_hyp_38964⟩ := hζ
  have hk : complexAnalyticDef_12 S (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) =
      complexAnalyticDef_12 S fun i => analyticOrderNatAt (fun s => ζ s i) 0 := by
    funext w i
    by_cases hS : S i
    · simp [complexAnalyticDef_12, hS, Nat.mul_div_cancel_left _ hS.1]
    · simp [complexAnalyticDef_12, hS]
  have hS : ∀ i, S i → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ζ s i ≠ 0 := by
    intro i hi
    obtain ⟨C, hC⟩ := hθ
    filter_upwards [h_step_hyp_38964] with s hs h0
    have h1 := (hC _ hs).1
    rw [Ne, inv_eq_zero, Finset.prod_eq_zero_iff] at h1
    exact h1 ⟨i, Finset.mem_univ _, by rw [h0, zero_pow hi.1.ne']⟩
  have h_step_hyp_47996 : ∀ᶠ s in 𝓝 (0 : ℂ), ζ s ∈ ball h_step_hyp_11688 ρ :=
    h_norm_lt_hyp_52.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h_step_hyp_59830)
  unfold TowerConstants.CoreArithmeticNs206
  filter_upwards [analytic_order_cont_eq_lem S ζ h_norm_lt_hyp_52 hS, complex_analytic_eventually_lem_40 (h_step_hyp_38964.and (nhdsWithin_le_nhds h_step_hyp_47996))]
    with r diff_on_diff_exists_lem_8 hr γ h_step_hyp_3590 h_mem_hyp_28 g' hg'
  obtain ⟨w, hwc, h_val_hyp_36, core_arithmetic_exists_lem_718⟩ := diff_on_diff_exists_lem_8
  have h_step_hyp_3614 : ∀ θ, E (w θ) = ζ (circleMap 0 r θ) := h_val_hyp_36
  have hwP : ∀ θ, w θ ∈ P := fun θ => ⟨by simpa [O, h_step_hyp_3614] using (hr θ).2, by simpa [hh, h_step_hyp_3614] using (hr θ).1.2⟩
  have h_cont_hyp_36 : ContinuousOn (fun θ => τ (w θ)) (Icc 0 (2 * Real.pi)) :=
    h_eq_hyp_2388.comp hwc.continuousOn fun θ _ => hwP θ
  have h_step_hyp_50760 : ∀ θ, A.π (τ (w θ)) = T.ι (ζ (circleMap 0 r θ)) := fun θ => by simp [h_step_hyp_28554, x, h_step_hyp_3614]
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := left_mem_Icc.2 (by positivity)
  obtain ⟨h₀, hh₀, -⟩ := A.principal.trans (τ (w 0)) (γ 0) (mem_univ _) (by rw [h_mem_hyp_28 0 h0, h_step_hyp_50760]; rfl)
  have heq := complex_analytic_prop_of_cont_lem_2 A.principal isPreconnected_Icc h_step_hyp_3590 ((A.principal.cont h₀).comp_continuousOn h_cont_hyp_36)
    (fun θ hθ => by
      show A.π (γ θ) = A.π (h₀ • τ (w θ))
      rw [A.principal.inv, h_mem_hyp_28 θ hθ, h_step_hyp_50760]; rfl) h0 hh₀.symm
    (right_mem_Icc.2 (by positivity))
  have IsTensorLiouvillePropPred10 : τ (w (2 * Real.pi)) = g (fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) := by
    rw [core_arithmetic_exists_lem_718, ← hk]
    exact hg _ _ (hwP 0)
  rw [isConj_iff]
  refine ⟨h₀, ?_⟩
  have h1 : (h₀ * g fun i => a i * analyticOrderNatAt (fun s => ζ s i) 0 / a i) • τ (w 0) = (g' * h₀) • τ (w 0) := by
    rw [mul_smul, mul_smul, ← IsTensorLiouvillePropPred10, hh₀, ← hg', heq]
    rfl
  have h2 := (A.principal.trans (τ (w 0)) ((g' * h₀) • τ (w 0)) (mem_univ _) (A.principal.inv _ _)).unique h1 rfl
  rw [h2, mul_inv_cancel_right]

end Arithmetic2.MilnorWood.WittSubspaceNs138
