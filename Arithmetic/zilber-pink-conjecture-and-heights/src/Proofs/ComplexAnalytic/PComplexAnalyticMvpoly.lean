import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet
import Proofs.CoreArithmetic.ComplexAnalyticNs6CoreArithmeticEq
import Proofs.ComplexAnalytic.ComplexAnalyticNs6AbsEq1334

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6.P
open MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428
open OptimalSubvarieties.MatrixLinearNs1428.P (mvpoly_poly_ne_zero_lem_112 mvpoly_poly_eq_lem_680 complex_analytic_eq_of_mvpoly_poly_lem_22 complex_analytic_eq_lem_932 complex_analytic_eq_lem_52 artin_galois_eq_zero_lem_192 complex_analytic_eq_zero_of_mvpoly_poly_lem)
open Matrix Complex Filter Topology Metric
variable {G : CoreArithmeticNs1034} {m : Type} [Fintype m] (U : MatrixLinearNs1134 G m)

theorem complex_analytic_prop_of_mvpoly_poly_lem_14 {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 G d e)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint G)}
    (hS : AnalyticMvpolyPolyStruct h S Γ) (F : WittSubspaceNs134 G d e → ℂ) (hA : ∀ p ∈ S, AnalyticAt ℂ F p) (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, IsAbsEqPred26 γ p.2) = F p)
    (hE : ∀ β, Lift h S β → AbelianHeightsNs380 fun u => F (β u)) : ComplexAnalyticNs22 S Prod.fst F := by
  obtain ⟨P, P0, hP⟩ := mvpoly_poly_ne_zero_lem_112 h (val_prod_le_lem S F) (core_arithmetic_eq_lem_372 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := analytic_mem_of_mvpoly_poly_lem_4 hS hF hw
    refine ⟨r, hr, _, mvpoly_poly_eq_lem_1986.image _, ?_, polynomial_rings_eq_lem_3516⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((polynomial_rings_eq_lem_4406 σ hσ).2 x hx))
      (analyticAt_id.prod ((polynomial_rings_eq_lem_4406 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := complex_analytic_exists_lem_82 core_arithmetic_eq_lem_10654 hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (polynomial_rings_eq_lem_4406 β hβ)
    obtain ⟨M, hM⟩ := (mvpoly_poly_eq_lem_1986.image C).bddAbove
    refine ⟨|M|, fun u u1 core_arithmetic_eq_lem_20322 v core_arithmetic_eq_lem_15176 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := polynomial_rings_eq_lem_3516 u (by linarith) v core_arithmetic_eq_lem_15176
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 core_arithmetic_eq_lem_20322).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem deriv_inj_eventually_lem (f : complexAnalyticDef_106 G → m) {v : complexAnalyticDef_90 G} (core_arithmetic_eq_lem_15176 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) (f p)

theorem core_arithmetic_iff_lem_874 (f : complexAnalyticDef_106 G → m) {v : complexAnalyticDef_90 G} (core_arithmetic_eq_lem_15176 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : complexAnalyticDef_90 G → complexAnalyticDef_90 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := core_arithmetic_eq_lem_1280 _ _ v (deriv_inj_eventually_lem U f core_arithmetic_eq_lem_15176) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact core_arithmetic_eq_lem_15176))

theorem complex_analytic_exists_of_deriv_inj_lem (fill : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (f : complexAnalyticDef_106 G → m) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1))
    (hx : ∀ j, ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) : ∃ P, IsMvpolyPolyPrimeEqPred U P := by
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, core_arithmetic_eq_lem_15176, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => mvpoly_poly_eq_lem_680 (U.matrix_linear_eq_lem_6810 y hy) b) hc core_arithmetic_eq_lem_15176 ?_
    filter_upwards [(mvpoly_poly_eq_lem_680 (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds core_arithmetic_eq_lem_15176] with y core_arithmetic_le_lem_1694 y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left core_arithmetic_le_lem_1694
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (complexAnalyticDef_106 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (complexAnalyticDef_106 G)) _ pr rfl
    (core_arithmetic_eq_lem_6542 m _ _ (f ∘ e) pr (complex_analytic_eq_lem_932 (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => complex_analytic_eq_lem_52 (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := core_arithmetic_iff_lem_874 U f hv1 hi
    refine artin_galois_eq_zero_lem_192 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, zmodDef_250 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, zmodDef_250, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v core_arithmetic_eq_lem_15176 => ?_)
    rw [← ev]
    exact hP v core_arithmetic_eq_lem_15176
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.matrix_linear_eq_lem_6810.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v core_arithmetic_eq_lem_15176 (ball_subset_closedBall b)
    exact ⟨_, k, (U.schemes_curves_eq_lem_248 γ hγ v core_arithmetic_eq_lem_15176).2⟩
  · rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ -
    let L : (Fin (Fintype.card (complexAnalyticDef_106 G)) → ℂ) →L[ℂ] complexAnalyticDef_90 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using core_arithmetic_eq_lem_15176)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.matrix_linear_eq_lem_6810 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.matrix_linear_eq_lem_6810 v core_arithmetic_eq_lem_15176).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', core_arithmetic_le_lem_4728⟩ := U.core_arithmetic_eq_lem_19028 v core_arithmetic_eq_lem_15176
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at core_arithmetic_le_lem_4728
    rw [d2.fderiv]
    intro a b k
    have linear_recurrence_eq_lem_486 : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have linear_recurrence_eq_lem_500 : L a = L b := core_arithmetic_le_lem_4728 (by simp only [ContinuousLinearMap.comp_apply, linear_recurrence_eq_lem_486])
    funext i
    simpa [L] using congrFun linear_recurrence_eq_lem_500 (e i)

theorem complex_analytic_eq_of_analytic_deriv_lem {P} (f : complexAnalyticDef_106 G → m) (IsConvexMeasureExistsPred82 : IsMvpolyPolyPrimeEqPred U P) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) {φ} (hφ : AnalyticOnNhd ℂ φ U.Ω)
    (hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (complexAnalyticDef_36 γ v) = φ v) (ht : ArtinGaloisNs2378 U φ) : ComplexAnalyticNs22 U.Ω (fun v p => U.x v (f p)) φ := by
  choose R MatrixLinearNs1918 hR using abs_eq_lem_1334 core_arithmetic_eq_lem_18598 core_arithmetic_eq_lem_2048 core_arithmetic_eq_lem_23034 core_arithmetic_eq_lem_6542 core_arithmetic_eq_lem_22606 G m U P f IsConvexMeasureExistsPred82
  obtain ⟨Q, hQ⟩ := core_arithmetic_eq_lem_2048 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [MatrixLinearNs1918 j, j.elim])
  have IsSubmoduleMatrixMatrixIffPred : ∀ p ∈ IsMvpolyPolyAbsEventuallyPred U Q, CoreArithmeticOneNs U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, MatrixLinearNs2180, hT⟩ := complex_analytic_prop_of_mvpoly_poly_lem_14 (core_arithmetic_eq_lem_6278 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : WittSubspaceNs134 G (complexAnalyticDef_106 G) Empty => p.2.1) (hφ _ (IsSubmoduleMatrixMatrixIffPred p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (IsSubmoduleMatrixMatrixIffPred p hp).2.1) fun β hβ => ht _ (matrix_linear_exists_of_poly_lem G m _ Empty U Q _ β IsSubmoduleMatrixMatrixIffPred hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) MatrixLinearNs2180,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => zmodDef_250 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v core_arithmetic_eq_lem_15176 => complex_analytic_eq_of_mvpoly_poly_lem_22 (deriv_inj_eventually_lem U f core_arithmetic_eq_lem_15176) (hφ v core_arithmetic_eq_lem_15176) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := core_arithmetic_iff_lem_874 U f hv1 hi
  filter_upwards [a1, (deriv_inj_eventually_lem U f hv1).continuousAt.eventually a2.eventually_nhds] with v mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  simp only [zmodDef_250, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    polynomial_rings_eq_lem_4406.self_of_nhds.1.prod analyticAt_const, by simp only [mvpoly_poly_eq_lem_1986], ?_⟩
  filter_upwards [polynomial_rings_eq_lem_4406, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact complex_analytic_eq_zero_of_mvpoly_poly_lem k this
  · exact j.elim

theorem core_arithmetic_eq_lem_7616 (fill : MatrixLinearNs2372.MvpolyPolyIdealStruct116) : MixedShimura.IsMatrixExistsPred116 := by
  intro G m _ U P Λ φ IsConvexMeasureExistsPred82 hc le artin_galois_mem_lem_526 matrix_linear_eq_lem_6810 inv ht
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : U.Ω.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => IsConvexMeasureExistsPred82.1.ne_top (Ideal.radical_eq_top.1 (by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), IsConvexMeasureExistsPred82.2, e, Set.image_empty, MvPolynomial.vanishingIdeal_empty]))
  obtain ⟨f, hf⟩ := U.core_arithmetic_eq_lem_19028 v core_arithmetic_eq_lem_15176
  let V : MatrixLinearNs1134 G m := ⟨Λ, U.Ω, U.x, U.isOpen, fun γ h => U.schemes_curves_eq_lem_3268 γ (le h), fun γ h => U.schemes_curves_eq_lem_248 γ (le h), U.matrix_linear_eq_lem_6810, U.core_arithmetic_eq_lem_19028, fun K k => by
    obtain ⟨K', a, b, c⟩ := U.proper K k
    refine ⟨⋃ q : U.Γ ⧸ Λ.subgroupOf U.Γ, complexAnalyticDef_36 (q.out⁻¹).1 '' K', Set.iUnion_subset fun q => Set.image_subset_iff.2 fun y h =>
      (U.schemes_curves_eq_lem_248 _ (q.out⁻¹).2 y (a h)).1, isCompact_iUnion fun q => b.image_of_continuousOn fun y h =>
        ((complex_analytic_mem_lem_50 G y).2 _ (U.schemes_curves_eq_lem_3268 _ (q.out⁻¹).2 y (a h))).1.continuousAt.continuousWithinAt, fun y h h' => ?_⟩
    obtain ⟨γ, i, j⟩ := c y h h'
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf U.Γ) ⟨γ, i⟩
    refine ⟨_, Λ.inv_mem s.2, Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨γ, i⟩, _, j, ?_⟩⟩
    rw [← (((complex_analytic_mem_lem_50 G y).2 γ (U.schemes_curves_eq_lem_3268 γ i y h)).2.2.2 _).2, e]
    simp⟩
  let V' : MatrixLinearNs1134 G (Option m) := ⟨Λ, U.Ω, fun v o => o.elim (φ v) (U.x v), U.isOpen, V.schemes_curves_eq_lem_3268, fun γ h y i =>
    ⟨(V.schemes_curves_eq_lem_248 γ h y i).1, by rw [inv γ h y i, (U.schemes_curves_eq_lem_248 γ (le h) y i).2]⟩, fun y i => analyticAt_pi_iff.2
      (Option.rec (matrix_linear_eq_lem_6810 y i) (analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 y i))), fun y i => (U.core_arithmetic_eq_lem_19028 y i).elim fun f h => ⟨some ∘ f, h⟩, fun K k =>
    (V.proper _ (k.image (continuous_pi fun j => continuous_apply (some j)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun y i j => h.2.2 y i ⟨_, j, rfl⟩⟩⟩
  exact ⟨V', rfl, rfl, rfl, complex_analytic_exists_of_deriv_inj_lem V' fill (some ∘ f) hc core_arithmetic_eq_lem_15176 hf
    (Option.rec (complex_analytic_eq_of_analytic_deriv_lem V f IsConvexMeasureExistsPred82 hc core_arithmetic_eq_lem_15176 hf matrix_linear_eq_lem_6810 inv ht) (abs_eq_lem_1334 core_arithmetic_eq_lem_18598 core_arithmetic_eq_lem_2048 core_arithmetic_eq_lem_23034 core_arithmetic_eq_lem_6542 core_arithmetic_eq_lem_22606 G m U P f IsConvexMeasureExistsPred82))⟩
end PureShimura.ComplexAnalyticNs6.P
