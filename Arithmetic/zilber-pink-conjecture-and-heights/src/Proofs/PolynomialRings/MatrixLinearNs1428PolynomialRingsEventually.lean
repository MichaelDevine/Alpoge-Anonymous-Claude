import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1428
open Filter Topology

theorem polynomial_rings_eventually_of_deriv_lem_2 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : E → F) (a : E) (e : E ≃L[ℂ] F) (hf : AnalyticAt ℂ f a)
    (hd : fderiv ℂ f a = (e : E →L[ℂ] F)) :
    ∃ ψ : F → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  have hs : HasStrictFDerivAt f (e : E →L[ℂ] F) a := hd ▸ hf.hasStrictFDerivAt
  obtain ⟨p, hp⟩ := hf
  refine ⟨hs.localInverse f e a, ?_, hs.eventually_left_inverse, hs.eventually_right_inverse⟩
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℂ E F).symm e := by
    rw [← hd, hp.fderiv_eq]; simp
  exact ⟨_, (hs.toOpenPartialHomeomorph f).hasFPowerSeriesAt_symm
    hs.mem_toOpenPartialHomeomorph_source hp h1⟩

theorem polynomial_rings_eventually_of_deriv_inj_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact polynomial_rings_eventually_of_deriv_lem_2 f a e hf (by ext x; rfl)

theorem mvpoly_poly_eq_lem_1252 : DerivInjStruct := by
  intro κ _ φ v hφ hi
  exact polynomial_rings_eventually_of_deriv_inj_lem φ v hφ hi

theorem mvpoly_poly_eq_lem_1420 {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem polynomial_rings_eq_of_mvpoly_poly_lem_862 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => zmodDef_250 P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => zmodDef_250 P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [zmodDef_250, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((mvpoly_poly_eq_lem_1420 (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem polynomial_rings_eq_lem_1542 : CoreArithmeticNs100 := by
  intro d _ P polynomial_rings_lt_lem_158 sumDef_200 h0 h1
  have h_mem_hyp_488 := polynomial_rings_eq_of_mvpoly_poly_lem_862 P
  have h_step_hyp_8586 : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, zmodDef_250 P q.1 q.2)) (polynomial_rings_lt_lem_158, sumDef_200) :=
    analyticAt_fst.prod (h_mem_hyp_488 _)
  have hL := (h_mem_hyp_488 (polynomial_rings_lt_lem_158, sumDef_200)).differentiableAt.hasFDerivAt
  have h_step_hyp_29972 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (polynomial_rings_lt_lem_158, sumDef_200))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => zmodDef_250 P q.1 q.2) (polynomial_rings_lt_lem_158, sumDef_200)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (zmodDef_250 (Polynomial.derivative P) polynomial_rings_lt_lem_158 sumDef_200) := by
    have A := hL.comp sumDef_200 (hasFDerivAt_prodMk_right polynomial_rings_lt_lem_158 sumDef_200)
    have B := ((Polynomial.map (MvPolynomial.eval polynomial_rings_lt_lem_158) P).hasDerivAt sumDef_200).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => zmodDef_250 P q.1 q.2) ∘ fun y : ℂ => (polynomial_rings_lt_lem_158, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval polynomial_rings_lt_lem_158) P).eval y := by
      funext y; rfl
    have e2 : zmodDef_250 (Polynomial.derivative P) polynomial_rings_lt_lem_158 sumDef_200 =
        (Polynomial.map (MvPolynomial.eval polynomial_rings_lt_lem_158) P).derivative.eval sumDef_200 := by
      simp only [zmodDef_250, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, zmodDef_250 P q.1 q.2)) (polynomial_rings_lt_lem_158, sumDef_200)) := by
    rw [h_step_hyp_29972.fderiv, injective_iff_map_eq_zero]
    intro v core_arithmetic_eq_lem_15176
    have hv1 : v.1 = 0 := congrArg Prod.fst core_arithmetic_eq_lem_15176
    have matrix_linear_eq_lem_4296 : (fderiv ℂ (fun q : (d → ℂ) × ℂ => zmodDef_250 P q.1 q.2) (polynomial_rings_lt_lem_158, sumDef_200)) v = 0 :=
      congrArg Prod.snd core_arithmetic_eq_lem_15176
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', matrix_linear_eq_lem_4296] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, h_step_hyp_8654, hleft, hright⟩ := polynomial_rings_eventually_of_deriv_inj_lem _ (polynomial_rings_lt_lem_158, sumDef_200) h_step_hyp_8586 hinj
  have h_step_hyp_7622 : ((polynomial_rings_lt_lem_158, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, zmodDef_250 P q.1 q.2)) (polynomial_rings_lt_lem_158, sumDef_200) := by
    simp [h0]
  have h_step_hyp_22298 : AnalyticAt ℂ ψ (polynomial_rings_lt_lem_158, 0) := by rw [h_step_hyp_7622]; exact h_step_hyp_8654
  have h_eventually_hyp_52 : ∀ᶠ z in 𝓝 ((polynomial_rings_lt_lem_158, 0) : (d → ℂ) × ℂ), ((ψ z).1, zmodDef_250 P (ψ z).1 (ψ z).2) = z := by
    rw [h_step_hyp_7622]; exact hright
  have h_eq_hyp_2418 : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) polynomial_rings_lt_lem_158 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (h_step_hyp_22298.comp_of_eq h_eq_hyp_2418 rfl), ?_, ?_, ?_⟩
  · have h_step_hyp_49946 : ψ (polynomial_rings_lt_lem_158, 0) = (polynomial_rings_lt_lem_158, sumDef_200) := by
      rw [h_step_hyp_7622]; exact hleft.self_of_nhds
    show (ψ (polynomial_rings_lt_lem_158, 0)).2 = sumDef_200
    rw [h_step_hyp_49946]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 polynomial_rings_lt_lem_158) (𝓝 (polynomial_rings_lt_lem_158, 0)) :=
      h_eq_hyp_2418.continuousAt.tendsto
    filter_upwards [ht.eventually h_eventually_hyp_52] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have core_arithmetic_exists_lem_718 : zmodDef_250 P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at core_arithmetic_exists_lem_718
    exact core_arithmetic_exists_lem_718
  · filter_upwards [hleft] with q hq h_eq_hyp_1520
    have hq' : ψ (q.1, 0) = q := by rw [← h_eq_hyp_1520]; exact hq
    exact (congrArg Prod.snd hq').symm

end MatrixLinearNs2372.MatrixLinearNs1428
