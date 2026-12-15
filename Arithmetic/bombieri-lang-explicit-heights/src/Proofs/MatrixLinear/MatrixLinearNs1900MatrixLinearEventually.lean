import Proofs.MatrixLinear.HyperbolicMvpolyPolyMvpoly
import Proofs.ComplexAnalytic.ComplexAnalyticNs102MvpolyPolyCont
import Proofs.MatrixLinear.MatrixLinearNs40ArtinGaloisIff

noncomputable section

open Metric Set Filter Topology

namespace Arithmetic2.Hyperbolic.MatrixLinearNs1900

variable {N n : ℕ}

theorem matrix_linear_eventually_lem_118 (C : Cone N n) {y : Space2 N} (V : Fin n → Space2 N)
    (hV : C.IsFrame y (Fin.cons y V)) : ∃ χ : Space2 n → Space2 N, AnalyticAt ℂ χ 0 ∧
      derivDef_128 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.IsFrame (χ t) (derivDef_128 χ t) := by
  classical
  obtain ⟨hy, h_ne_hyp_236, h_witt_ne_hyp⟩ := hV
  obtain ⟨μ, hμ, hloc⟩ := MatrixLinearNs40.mvpoly_poly_lin_indep_eventually_lem C hy
  let g : Fin C.val_fld_3402 → Space2 N := fun a => deriv_sum_eq_lem_42 (C.eqn (μ a)) y
  let F : Space2 N → Space2 C.val_fld_3402 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  choose L hL h_step_hyp_54720 using fun a => ComplexAnalyticNs102.mvpoly_poly_eq_lem_106 (C.eqn (μ a)) y
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.pi L) y := hasStrictFDerivAt_pi.2 hL
  obtain ⟨U₀, hU₀⟩ := (Matrix.of g).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (MatrixLinearNs40.matrix_surj_prop_of_lin_indep_lem_2 g hμ))
  let U : Space2 C.val_fld_3402 →L[ℂ] Space2 N := LinearMap.toContinuousLinearMap U₀
  have hLU : ∀ w, ContinuousLinearMap.pi L (U w) = w := by
    intro w
    funext a
    have h := congr_fun (LinearMap.congr_fun hU₀ w) a
    simpa [h_step_hyp_54720, Matrix.mulVec, U, g] using h
  let A : Space2 n →L[ℂ] Space2 N := ∑ j, (ContinuousLinearMap.proj j).smulRight (V j)
  have hA : ∀ t, A t = ∑ j, t j • V j := fun t => by simp [A]
  have h_step_hyp_36432 : ∀ t, ContinuousLinearMap.pi L (A t) = 0 := by
    intro t
    funext a
    have hT : ∀ j, deriv_sum_eq_lem_42 (C.eqn (μ a)) y ⬝ᵥ V j = 0 := fun j => by
      simpa using h_ne_hyp_236 j.succ (μ a)
    simp [hA, map_sum, map_smul, h_step_hyp_54720, hT]
  let Φ' : Space2 n × Space2 C.val_fld_3402 →L[ℂ] Space2 N :=
    A.comp (ContinuousLinearMap.fst ℂ _ _) + U.comp (ContinuousLinearMap.snd ℂ _ _)
  let Φ : Space2 n × Space2 C.val_fld_3402 → Space2 N := fun p => y + Φ' p
  have hΦ : ∀ p, HasStrictFDerivAt Φ Φ' p := fun p => Φ'.hasStrictFDerivAt.const_add y
  have h_step_hyp_7622 : Φ 0 = y := by simp [Φ]
  let Λ : Space2 n × Space2 C.val_fld_3402 → Space2 n × Space2 C.val_fld_3402 := fun p => (p.1, F (Φ p))
  have hF0 : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (Φ 0) := by rw [h_step_hyp_7622]; exact hF
  have h_step_hyp_27026 : HasStrictFDerivAt Λ ((ContinuousLinearMap.fst ℂ _ _).prod ((ContinuousLinearMap.pi L).comp Φ')) 0 :=
    hasStrictFDerivAt_fst.prodMk (hF0.comp 0 (hΦ 0))
  let e := ContinuousLinearEquiv.refl ℂ (Space2 n × Space2 C.val_fld_3402)
  have coreArithmeticDef_2274 : (ContinuousLinearMap.fst ℂ (Space2 n) (Space2 C.val_fld_3402)).prod ((ContinuousLinearMap.pi L).comp Φ') =
      (e : (Space2 n × Space2 C.val_fld_3402) →L[ℂ] (Space2 n × Space2 C.val_fld_3402)) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    simp [Φ', h_step_hyp_36432, hLU, e]
  have hΛ : HasStrictFDerivAt Λ (e : (Space2 n × Space2 C.val_fld_3402) →L[ℂ] (Space2 n × Space2 C.val_fld_3402)) 0 := coreArithmeticDef_2274 ▸ h_step_hyp_27026
  have h_lt_hyp_644 : F y = 0 := funext fun a => hy.2 (μ a)
  have h_le_hyp_6862 : Λ 0 = 0 := by simp [Λ, h_step_hyp_7622, h_lt_hyp_644]
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hs : (0 : Space2 n × Space2 C.val_fld_3402) ∈ P.source := hΛ.mem_toOpenPartialHomeomorph_source
  have ht : (0 : Space2 n × Space2 C.val_fld_3402) ∈ P.target := by
    simpa [h_le_hyp_6862] using hΛ.image_mem_toOpenPartialHomeomorph_target
  have hP0 : P.symm 0 = 0 := by
    have := P.left_inv hs
    simpa [P, h_le_hyp_6862] using this
  have h_step_hyp_22346 : AnalyticAt ℂ Λ 0 := by
    refine analyticAt_fst.prod ?_
    have hFa : AnalyticAt ℂ F (Φ 0) := AnalyticAt.pi fun a => ComplexAnalyticNs102.mvpoly_poly_eq_lem_776 _ _
    exact hFa.comp (analyticAt_const.add (Φ'.analyticAt _))
  have hsymm : AnalyticAt ℂ P.symm 0 := by
    refine P.analyticAt_symm (i := e) ht ?_ ?_
    · simpa [hP0, P] using h_step_hyp_22346
    · simpa [hP0, P] using hΛ.hasFDerivAt.fderiv
  let χ : Space2 n → Space2 N := fun t => Φ (P.symm (t, 0))
  have h_step_hyp_49946 : ((0 : Space2 n), (0 : Space2 C.val_fld_3402)) = 0 := rfl
  have core_arithmetic_prop_lem_2620 : Tendsto (fun t : Space2 n => (t, (0 : Space2 C.val_fld_3402))) (𝓝 0) (𝓝 0) := by
    rw [← h_step_hyp_49946]
    exact (continuous_id.prodMk (continuous_const (y := (0 : Space2 C.val_fld_3402)))).tendsto (0 : Space2 n)
  have h_step_hyp_40158 : AnalyticAt ℂ (fun t : Space2 n => (t, (0 : Space2 C.val_fld_3402))) 0 := analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℂ (fun t : Space2 n => P.symm (t, 0)) 0 :=
    AnalyticAt.comp (g := P.symm) (f := fun t : Space2 n => (t, (0 : Space2 C.val_fld_3402))) (x := 0) hsymm h_step_hyp_40158
  have h_step_hyp_54714 : AnalyticAt ℂ χ 0 := (analyticAt_const.add (Φ'.analyticAt _)).comp hψ
  have h_le_hyp_8654 : χ 0 = y := by
    show Φ (P.symm ((0 : Space2 n), (0 : Space2 C.val_fld_3402))) = y
    rw [Prod.mk_zero_zero, hP0, h_step_hyp_7622]
  have hinv : HasStrictFDerivAt P.symm (e.symm : (Space2 n × Space2 C.val_fld_3402) →L[ℂ] (Space2 n × Space2 C.val_fld_3402)) 0 := by
    have := hΛ.to_localInverse
    rw [h_le_hyp_6862] at this
    exact this
  have h_step_hyp_52948 : HasFDerivAt (fun t : Space2 n => P.symm (t, 0))
      ((e.symm : (Space2 n × Space2 C.val_fld_3402) →L[ℂ] (Space2 n × Space2 C.val_fld_3402)).comp
        (ContinuousLinearMap.inl ℂ (Space2 n) (Space2 C.val_fld_3402))) 0 :=
    have h1 : HasFDerivAt P.symm (e.symm : (Space2 n × Space2 C.val_fld_3402) →L[ℂ] (Space2 n × Space2 C.val_fld_3402))
        ((ContinuousLinearMap.inl ℂ (Space2 n) (Space2 C.val_fld_3402)) 0) := hinv.hasFDerivAt
    h1.comp (0 : Space2 n) (ContinuousLinearMap.inl ℂ (Space2 n) (Space2 C.val_fld_3402)).hasFDerivAt
  have hD : HasFDerivAt χ (Φ'.comp ((e.symm : (Space2 n × Space2 C.val_fld_3402) →L[ℂ] (Space2 n × Space2 C.val_fld_3402)).comp
      (ContinuousLinearMap.inl ℂ (Space2 n) (Space2 C.val_fld_3402)))) 0 :=
    (hΦ _).hasFDerivAt.comp (0 : Space2 n) h_step_hyp_52948
  have h_eq_hyp_5496 : derivDef_128 χ 0 = Fin.cons y V := by
    unfold derivDef_128
    rw [h_le_hyp_8654, hD.fderiv]
    congr 1
    funext j
    simp [Φ', e, hA, convexMeasureDef_898, Pi.single_apply, ite_smul]
  have hT : ∀ᶠ t in 𝓝 (0 : Space2 n), ((t, (0 : Space2 C.val_fld_3402)) ∈ P.target) :=
    core_arithmetic_prop_lem_2620.eventually (P.open_target.mem_nhds ht)
  have h_step_hyp_10432 : ∀ᶠ t in 𝓝 (0 : Space2 n), F (χ t) = 0 := hT.mono fun t h_ne_hyp_304 => by
    have := P.right_inv h_ne_hyp_304
    exact congrArg Prod.snd this
  have h_ne_zero_hyp_686 : Tendsto χ (𝓝 0) (𝓝 y) := h_le_hyp_8654 ▸ h_step_hyp_54714.continuousAt.tendsto
  have h_mem_hyp_2430 : ∀ᶠ t in 𝓝 (0 : Space2 n), χ t ∈ C.matrix_linear_nonempty_lem_12 :=
    ((h_ne_zero_hyp_686.eventually hloc).and h_step_hyp_10432).mono fun t h => h.1 fun a => congrFun h.2 a
  have hcont : ContinuousAt (fun t => derivDef_128 χ t) 0 := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [derivDef_128] using h_step_hyp_54714.continuousAt
    · simpa [derivDef_128] using h_step_hyp_54714.fderiv.continuousAt.clm_apply continuousAt_const
  have h_step_hyp_15964 : ∀ᶠ t in 𝓝 (0 : Space2 n), LinearIndependent ℂ (derivDef_128 χ t) := by
    have h1 := hcont.tendsto
    rw [h_eq_hyp_5496] at h1
    exact h1.eventually h_witt_ne_hyp.eventually
  refine ⟨χ, h_step_hyp_54714, h_eq_hyp_5496, ?_⟩
  filter_upwards [h_mem_hyp_2430.eventually_nhds, h_step_hyp_54714.eventually_analyticAt, h_step_hyp_15964] with t ht core_arithmetic_prop_lem_2528 hli
  refine ⟨ht.self_of_nhds, fun a => ?_, hli⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · intro j
    obtain ⟨d, hd⟩ := C.homogeneous j
    simp only [derivDef_128, Fin.cons_zero]
    rw [ComplexAnalyticNs102.mvpoly_poly_eq_lem_2518 hd, (ht.self_of_nhds).2 j, mul_zero]
  · intro j
    obtain ⟨h_step_hyp_24636, h_step_hyp_10350, h_step_hyp_47748⟩ := ComplexAnalyticNs102.mvpoly_poly_eq_lem_106 (C.eqn j) (χ t)
    have h1 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (h_step_hyp_24636.comp (fderiv ℂ χ t)) t :=
      h_step_hyp_10350.hasFDerivAt.comp t core_arithmetic_prop_lem_2528.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (0 : Space2 n →L[ℂ] ℂ) t :=
      (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq (ht.mono fun s hs => hs.2 j)
    have h3 := congrArg (fun D : Space2 n →L[ℂ] ℂ => D (convexMeasureDef_898 i)) (h1.unique h2)
    simp only [derivDef_128, Fin.cons_succ]
    rw [← h_step_hyp_47748]
    simpa using h3

end Arithmetic2.Hyperbolic.MatrixLinearNs1900
