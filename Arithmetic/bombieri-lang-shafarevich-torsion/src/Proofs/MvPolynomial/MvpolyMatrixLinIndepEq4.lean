import Proofs.Measure.MeasureIntegrableIntegral18
import Proofs.Derivation.DerivationMvpolyMatrix9
import Proofs.Derivation.DerivationMvpolyMatrixIff3

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.MvpolyMatrixNs32

variable {N n : ℕ}

theorem complex_analytic_eq_lem_16 (C : Cone N n) {y : AuxStruct22 N} (V : Fin n → AuxStruct22 N)
    (hV : C.AuxNs564 y (Fin.cons y V)) : ∃ χ : AuxStruct22 n → AuxStruct22 N, AnalyticAt ℂ χ 0 ∧
      complexDerivDef_41 χ 0 = Fin.cons y V ∧ ∀ᶠ t in 𝓝 0, C.AuxNs564 (χ t) (complexDerivDef_41 χ t) := by
  classical
  obtain ⟨hy, h_step_28709, h_step_1174⟩ := hV
  obtain ⟨μ, hμ, hloc⟩ := DerivationMvpolyNs2.mvpoly_lin_indep_eq_zero_lem C hy
  let g : Fin C.fld_1519 → AuxStruct22 N := fun a => aux_sym_5438 (C.eqn (μ a)) y
  let F : AuxStruct22 N → AuxStruct22 C.fld_1519 := fun z a => MvPolynomial.eval z (C.eqn (μ a))
  choose L hL h_step_48459 using fun a => DerivationMvpolyNs21.mvpoly_complex_lem_5 (C.eqn (μ a)) y
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.pi L) y := hasStrictFDerivAt_pi.2 hL
  obtain ⟨U₀, hU₀⟩ := (Matrix.of g).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (DerivationMvpolyNs2.matrix_surjective_of_lin_indep_complex_lem_2 g hμ))
  let U : AuxStruct22 C.fld_1519 →L[ℂ] AuxStruct22 N := LinearMap.toContinuousLinearMap U₀
  have hLU : ∀ w, ContinuousLinearMap.pi L (U w) = w := by
    intro w
    funext a
    have h := congr_fun (LinearMap.congr_fun hU₀ w) a
    simpa [h_step_48459, Matrix.mulVec, U, g] using h
  let A : AuxStruct22 n →L[ℂ] AuxStruct22 N := ∑ j, (ContinuousLinearMap.proj j).smulRight (V j)
  have hA : ∀ t, A t = ∑ j, t j • V j := fun t => by simp [A]
  have h_step_32148 : ∀ t, ContinuousLinearMap.pi L (A t) = 0 := by
    intro t
    funext a
    have hT : ∀ j, aux_sym_5438 (C.eqn (μ a)) y ⬝ᵥ V j = 0 := fun j => by
      simpa using h_step_28709 j.succ (μ a)
    simp [hA, map_sum, map_smul, h_step_48459, hT]
  let Φ' : AuxStruct22 n × AuxStruct22 C.fld_1519 →L[ℂ] AuxStruct22 N :=
    A.comp (ContinuousLinearMap.fst ℂ _ _) + U.comp (ContinuousLinearMap.snd ℂ _ _)
  let Φ : AuxStruct22 n × AuxStruct22 C.fld_1519 → AuxStruct22 N := fun p => y + Φ' p
  have hΦ : ∀ p, HasStrictFDerivAt Φ Φ' p := fun p => Φ'.hasStrictFDerivAt.const_add y
  have h_step_6692 : Φ 0 = y := by simp [Φ]
  let Λ : AuxStruct22 n × AuxStruct22 C.fld_1519 → AuxStruct22 n × AuxStruct22 C.fld_1519 := fun p => (p.1, F (Φ p))
  have hF0 : HasStrictFDerivAt F (ContinuousLinearMap.pi L) (Φ 0) := by rw [h_step_6692]; exact hF
  have h_step_23900 : HasStrictFDerivAt Λ ((ContinuousLinearMap.fst ℂ _ _).prod ((ContinuousLinearMap.pi L).comp Φ')) 0 :=
    hasStrictFDerivAt_fst.prodMk (hF0.comp 0 (hΦ 0))
  let e := ContinuousLinearEquiv.refl ℂ (AuxStruct22 n × AuxStruct22 C.fld_1519)
  have aux_sym_8526 : (ContinuousLinearMap.fst ℂ (AuxStruct22 n) (AuxStruct22 C.fld_1519)).prod ((ContinuousLinearMap.pi L).comp Φ') =
      (e : (AuxStruct22 n × AuxStruct22 C.fld_1519) →L[ℂ] (AuxStruct22 n × AuxStruct22 C.fld_1519)) := by
    refine ContinuousLinearMap.ext fun p => Prod.ext rfl ?_
    simp [Φ', h_step_32148, hLU, e]
  have hΛ : HasStrictFDerivAt Λ (e : (AuxStruct22 n × AuxStruct22 C.fld_1519) →L[ℂ] (AuxStruct22 n × AuxStruct22 C.fld_1519)) 0 := aux_sym_8526 ▸ h_step_23900
  have h_step_16711 : F y = 0 := funext fun a => hy.2 (μ a)
  have h_step_24673 : Λ 0 = 0 := by simp [Λ, h_step_6692, h_step_16711]
  let P := hΛ.toOpenPartialHomeomorph Λ
  have hs : (0 : AuxStruct22 n × AuxStruct22 C.fld_1519) ∈ P.source := hΛ.mem_toOpenPartialHomeomorph_source
  have ht : (0 : AuxStruct22 n × AuxStruct22 C.fld_1519) ∈ P.target := by
    simpa [h_step_24673] using hΛ.image_mem_toOpenPartialHomeomorph_target
  have hP0 : P.symm 0 = 0 := by
    have := P.left_inv hs
    simpa [P, h_step_24673] using this
  have h_step_19756 : AnalyticAt ℂ Λ 0 := by
    refine analyticAt_fst.prod ?_
    have hFa : AnalyticAt ℂ F (Φ 0) := AnalyticAt.pi fun a => DerivationMvpolyNs21.aux_sym_3368 _ _
    exact hFa.comp (analyticAt_const.add (Φ'.analyticAt _))
  have hsymm : AnalyticAt ℂ P.symm 0 := by
    refine P.analyticAt_symm (i := e) ht ?_ ?_
    · simpa [hP0, P] using h_step_19756
    · simpa [hP0, P] using hΛ.hasFDerivAt.fderiv
  let χ : AuxStruct22 n → AuxStruct22 N := fun t => Φ (P.symm (t, 0))
  have h_step_44196 : ((0 : AuxStruct22 n), (0 : AuxStruct22 C.fld_1519)) = 0 := rfl
  have aux_sym_7472 : Tendsto (fun t : AuxStruct22 n => (t, (0 : AuxStruct22 C.fld_1519))) (𝓝 0) (𝓝 0) := by
    rw [← h_step_44196]
    exact (continuous_id.prodMk (continuous_const (y := (0 : AuxStruct22 C.fld_1519)))).tendsto (0 : AuxStruct22 n)
  have h_step_35454 : AnalyticAt ℂ (fun t : AuxStruct22 n => (t, (0 : AuxStruct22 C.fld_1519))) 0 := analyticAt_id.prod analyticAt_const
  have hψ : AnalyticAt ℂ (fun t : AuxStruct22 n => P.symm (t, 0)) 0 :=
    AnalyticAt.comp (g := P.symm) (f := fun t : AuxStruct22 n => (t, (0 : AuxStruct22 C.fld_1519))) (x := 0) hsymm h_step_35454
  have h_step_48452 : AnalyticAt ℂ χ 0 := (analyticAt_const.add (Φ'.analyticAt _)).comp hψ
  have h_step_30991 : χ 0 = y := by
    show Φ (P.symm ((0 : AuxStruct22 n), (0 : AuxStruct22 C.fld_1519))) = y
    rw [Prod.mk_zero_zero, hP0, h_step_6692]
  have hinv : HasStrictFDerivAt P.symm (e.symm : (AuxStruct22 n × AuxStruct22 C.fld_1519) →L[ℂ] (AuxStruct22 n × AuxStruct22 C.fld_1519)) 0 := by
    have := hΛ.to_localInverse
    rw [h_step_24673] at this
    exact this
  have h_step_46883 : HasFDerivAt (fun t : AuxStruct22 n => P.symm (t, 0))
      ((e.symm : (AuxStruct22 n × AuxStruct22 C.fld_1519) →L[ℂ] (AuxStruct22 n × AuxStruct22 C.fld_1519)).comp
        (ContinuousLinearMap.inl ℂ (AuxStruct22 n) (AuxStruct22 C.fld_1519))) 0 :=
    have h1 : HasFDerivAt P.symm (e.symm : (AuxStruct22 n × AuxStruct22 C.fld_1519) →L[ℂ] (AuxStruct22 n × AuxStruct22 C.fld_1519))
        ((ContinuousLinearMap.inl ℂ (AuxStruct22 n) (AuxStruct22 C.fld_1519)) 0) := hinv.hasFDerivAt
    h1.comp (0 : AuxStruct22 n) (ContinuousLinearMap.inl ℂ (AuxStruct22 n) (AuxStruct22 C.fld_1519)).hasFDerivAt
  have hD : HasFDerivAt χ (Φ'.comp ((e.symm : (AuxStruct22 n × AuxStruct22 C.fld_1519) →L[ℂ] (AuxStruct22 n × AuxStruct22 C.fld_1519)).comp
      (ContinuousLinearMap.inl ℂ (AuxStruct22 n) (AuxStruct22 C.fld_1519)))) 0 :=
    (hΦ _).hasFDerivAt.comp (0 : AuxStruct22 n) h_step_46883
  have h_step_31635 : complexDerivDef_41 χ 0 = Fin.cons y V := by
    unfold complexDerivDef_41
    rw [h_step_30991, hD.fderiv]
    congr 1
    funext j
    simp [Φ', e, hA, aux_decl_1015, Pi.single_apply, ite_smul]
  have hT : ∀ᶠ t in 𝓝 (0 : AuxStruct22 n), ((t, (0 : AuxStruct22 C.fld_1519)) ∈ P.target) :=
    aux_sym_7472.eventually (P.open_target.mem_nhds ht)
  have h_step_9177 : ∀ᶠ t in 𝓝 (0 : AuxStruct22 n), F (χ t) = 0 := hT.mono fun t h_step_36891 => by
    have := P.right_inv h_step_36891
    exact congrArg Prod.snd this
  have h_step_20209 : Tendsto χ (𝓝 0) (𝓝 y) := h_step_30991 ▸ h_step_48452.continuousAt.tendsto
  have h_step_31441 : ∀ᶠ t in 𝓝 (0 : AuxStruct22 n), χ t ∈ C.aux_sym_8060 :=
    ((h_step_20209.eventually hloc).and h_step_9177).mono fun t h => h.1 fun a => congrFun h.2 a
  have hcont : ContinuousAt (fun t => complexDerivDef_41 χ t) 0 := by
    refine continuousAt_pi.2 fun a => ?_
    refine Fin.cases ?_ (fun i => ?_) a
    · simpa [complexDerivDef_41] using h_step_48452.continuousAt
    · simpa [complexDerivDef_41] using h_step_48452.fderiv.continuousAt.clm_apply continuousAt_const
  have h_step_14086 : ∀ᶠ t in 𝓝 (0 : AuxStruct22 n), LinearIndependent ℂ (complexDerivDef_41 χ t) := by
    have h1 := hcont.tendsto
    rw [h_step_31635] at h1
    exact h1.eventually h_step_1174.eventually
  refine ⟨χ, h_step_48452, h_step_31635, ?_⟩
  filter_upwards [h_step_31441.eventually_nhds, h_step_48452.eventually_analyticAt, h_step_14086] with t ht aux_sym_7163 hli
  refine ⟨ht.self_of_nhds, fun a => ?_, hli⟩
  refine Fin.cases ?_ (fun i => ?_) a
  · intro j
    obtain ⟨d, hd⟩ := C.homogeneous j
    simp only [complexDerivDef_41, Fin.cons_zero]
    rw [DerivationMvpolyNs21.eval_eq_of_mvpoly_complex_lem_31 hd, (ht.self_of_nhds).2 j, mul_zero]
  · intro j
    obtain ⟨h_step_21805, h_step_9096, h_step_42251⟩ := DerivationMvpolyNs21.mvpoly_complex_lem_5 (C.eqn j) (χ t)
    have h1 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (h_step_21805.comp (fderiv ℂ χ t)) t :=
      h_step_9096.hasFDerivAt.comp t aux_sym_7163.differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun s => MvPolynomial.eval (χ s) (C.eqn j)) (0 : AuxStruct22 n →L[ℂ] ℂ) t :=
      (hasFDerivAt_const (0 : ℂ) t).congr_of_eventuallyEq (ht.mono fun s hs => hs.2 j)
    have h3 := congrArg (fun D : AuxStruct22 n →L[ℂ] ℂ => D (aux_decl_1015 i)) (h1.unique h2)
    simp only [complexDerivDef_41, Fin.cons_succ]
    rw [← h_step_42251]
    simpa using h3

end aux_sym_5167.AuxNs5459.MvpolyMatrixNs32
