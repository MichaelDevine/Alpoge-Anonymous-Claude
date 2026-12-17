import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix21
set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475
open Filter Topology

theorem complex_analytic_eq_of_deriv_lem_3 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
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

theorem complex_analytic_eq_of_deriv_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (f : E → E) (a : E) (hf : AnalyticAt ℂ f a) (hi : Function.Injective (fderiv ℂ f a)) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (f a) ∧ (∀ᶠ y in 𝓝 a, ψ (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f a), f (ψ z) = z := by
  haveI : CompleteSpace E := FiniteDimensional.complete ℂ E
  let e : E ≃L[ℂ] E :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℂ f a : E →ₗ[ℂ] E) hi).toContinuousLinearEquiv
  exact complex_analytic_eq_of_deriv_lem_3 f a e hf (by ext x; rfl)

theorem aux_lem_15424 : complexAnalyticDerivDef_5 := by
  intro κ _ φ v hφ hi
  exact complex_analytic_eq_of_deriv_lem_4 φ v hφ hi

theorem mvpoly_complex_lem_17 {d : Type} [Fintype d] (c : MvPolynomial d ℂ) (w : d → ℂ) :
    AnalyticAt ℂ (fun w : d → ℂ => MvPolynomial.eval w c) w := by
  induction c using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    have hi : AnalyticAt ℂ (fun w : d → ℂ => w i) w :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : d => ℂ) i).analyticAt w
    simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul hi

theorem complex_analytic_of_mvpoly_lem_15 {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) (q : (d → ℂ) × ℂ) :
    AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => aux_sym_7206 P q.1 q.2) q := by
  have h : (fun q : (d → ℂ) × ℂ => aux_sym_7206 P q.1 q.2) = fun q =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i := by
    funext q
    simp only [aux_sym_7206, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  rw [h]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := q) (Finset.range (P.natDegree + 1))
    (f := fun i (q : (d → ℂ) × ℂ) => MvPolynomial.eval q.1 (P.coeff i) * q.2 ^ i)
    (fun i _ => ((mvpoly_complex_lem_17 (P.coeff i) q.1).comp analyticAt_fst).mul (analyticAt_snd.pow i))
  convert this using 1
  funext q
  simp [Finset.sum_apply]

theorem aux_lem_7285 : AuxNs195 := by
  intro d _ P aux_sym_6643 aux_sym_3129 h0 h1
  have h_step_5792 := complex_analytic_of_mvpoly_lem_15 P
  have h_step_7561 : AnalyticAt ℂ (fun q : (d → ℂ) × ℂ => (q.1, aux_sym_7206 P q.1 q.2)) (aux_sym_6643, aux_sym_3129) :=
    analyticAt_fst.prod (h_step_5792 _)
  have hL := (h_step_5792 (aux_sym_6643, aux_sym_3129)).differentiableAt.hasFDerivAt
  have h_step_26462 := (hasFDerivAt_fst (𝕜 := ℂ) (p := (aux_sym_6643, aux_sym_3129))).prodMk hL
  have hcomp : (fderiv ℂ (fun q : (d → ℂ) × ℂ => aux_sym_7206 P q.1 q.2) (aux_sym_6643, aux_sym_3129)).comp
      (ContinuousLinearMap.inr ℂ (d → ℂ) ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (aux_sym_7206 (Polynomial.derivative P) aux_sym_6643 aux_sym_3129) := by
    have A := hL.comp aux_sym_3129 (hasFDerivAt_prodMk_right aux_sym_6643 aux_sym_3129)
    have B := ((Polynomial.map (MvPolynomial.eval aux_sym_6643) P).hasDerivAt aux_sym_3129).hasFDerivAt
    refine A.unique ?_
    have e1 : ((fun q : (d → ℂ) × ℂ => aux_sym_7206 P q.1 q.2) ∘ fun y : ℂ => (aux_sym_6643, y)) =
        fun y => (Polynomial.map (MvPolynomial.eval aux_sym_6643) P).eval y := by
      funext y; rfl
    have e2 : aux_sym_7206 (Polynomial.derivative P) aux_sym_6643 aux_sym_3129 =
        (Polynomial.map (MvPolynomial.eval aux_sym_6643) P).derivative.eval aux_sym_3129 := by
      simp only [aux_sym_7206, Polynomial.derivative_map]
    rw [e1, e2]
    exact B
  have hinj : Function.Injective
      (fderiv ℂ (fun q : (d → ℂ) × ℂ => (q.1, aux_sym_7206 P q.1 q.2)) (aux_sym_6643, aux_sym_3129)) := by
    rw [h_step_26462.fderiv, injective_iff_map_eq_zero]
    intro v aux_sym_6589
    have hv1 : v.1 = 0 := congrArg Prod.fst aux_sym_6589
    have aux_sym_3543 : (fderiv ℂ (fun q : (d → ℂ) × ℂ => aux_sym_7206 P q.1 q.2) (aux_sym_6643, aux_sym_3129)) v = 0 :=
      congrArg Prod.snd aux_sym_6589
    have hv' : v = (0, v.2) := Prod.ext hv1 rfl
    have h3 := congrArg (fun L : ℂ →L[ℂ] ℂ => L v.2) hcomp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, smul_eq_mul] at h3
    rw [← hv', aux_sym_3543] at h3
    have h4 : v.2 = 0 := by
      rcases mul_eq_zero.1 h3.symm with h | h
      · exact h
      · exact absurd h h1
    exact Prod.ext hv1 h4
  obtain ⟨ψ, h_step_7609, hleft, hright⟩ := complex_analytic_eq_of_deriv_lem_4 _ (aux_sym_6643, aux_sym_3129) h_step_7561 hinj
  have h_step_6692 : ((aux_sym_6643, (0 : ℂ)) : (d → ℂ) × ℂ) =
      (fun q : (d → ℂ) × ℂ => (q.1, aux_sym_7206 P q.1 q.2)) (aux_sym_6643, aux_sym_3129) := by
    simp [h0]
  have h_step_19716 : AnalyticAt ℂ ψ (aux_sym_6643, 0) := by rw [h_step_6692]; exact h_step_7609
  have h_step_10661 : ∀ᶠ z in 𝓝 ((aux_sym_6643, 0) : (d → ℂ) × ℂ), ((ψ z).1, aux_sym_7206 P (ψ z).1 (ψ z).2) = z := by
    rw [h_step_6692]; exact hright
  have h_step_13798 : AnalyticAt ℂ (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) aux_sym_6643 :=
    analyticAt_id.prod analyticAt_const
  refine ⟨fun w => (ψ (w, 0)).2, analyticAt_snd.comp (h_step_19716.comp_of_eq h_step_13798 rfl), ?_, ?_, ?_⟩
  · have h_step_44196 : ψ (aux_sym_6643, 0) = (aux_sym_6643, aux_sym_3129) := by
      rw [h_step_6692]; exact hleft.self_of_nhds
    show (ψ (aux_sym_6643, 0)).2 = aux_sym_3129
    rw [h_step_44196]
  · have ht : Tendsto (fun w : d → ℂ => ((w, (0 : ℂ)) : (d → ℂ) × ℂ)) (𝓝 aux_sym_6643) (𝓝 (aux_sym_6643, 0)) :=
      h_step_13798.continuousAt.tendsto
    filter_upwards [ht.eventually h_step_10661] with w hw
    have hw1 : (ψ (w, 0)).1 = w := congrArg Prod.fst hw
    have aux_sym_5848 : aux_sym_7206 P (ψ (w, 0)).1 (ψ (w, 0)).2 = 0 := congrArg Prod.snd hw
    rw [hw1] at aux_sym_5848
    exact aux_sym_5848
  · filter_upwards [hleft] with q hq h_step_8840
    have hq' : ψ (q.1, 0) = q := by rw [← h_step_8840]; exact hq
    exact (congrArg Prod.snd hq').symm

end aux_sym_9078.aux_sym_5475
