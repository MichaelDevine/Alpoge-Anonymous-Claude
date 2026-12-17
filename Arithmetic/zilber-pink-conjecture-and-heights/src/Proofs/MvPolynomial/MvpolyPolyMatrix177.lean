import Proofs.Convex.ConvexMatrixDetDefs2
import Proofs.Matrix.MatrixComplexFilter18
import Proofs.MvPolynomial.MvpolyMatrixLinearMap24

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298.P
open aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475
open aux_sym_2832.aux_sym_5475.P (mvpoly_poly_ne_zero_of_dist_lem complex_analytic_of_mvpoly_lem_9 complex_analytic_of_mvpoly_lem_7 of_complex_lem_864 of_complex_lem_46 aux_eq_zero_lem_472 eq_zero_of_mvpoly_poly_lem_2)
open Matrix Complex Filter Topology Metric
variable {G : AuxStruct92} {m : Type} [Fintype m] (U : AuxNs2909 G m)

theorem aux_sym_5449 {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (aux_sym_953 G d e)} {Γ : Subgroup (aux_sym_5458 G)}
    (hS : MvpolySubgroupComplexStruct6 h S Γ) (F : aux_sym_953 G d e → ℂ) (hA : ∀ p ∈ S, AnalyticAt ℂ F p) (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, aux_sym_5466 γ p.2) = F p)
    (hE : ∀ β, Lift h S β → AuxNs4489 fun u => F (β u)) : AuxNs1017 S Prod.fst F := by
  obtain ⟨P, P0, hP⟩ := mvpoly_poly_ne_zero_of_dist_lem h (aux_sym_5600 S F) (aux_lem_686 d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_dist_eq_of_mvpoly_lem_2 hS hF hw
    refine ⟨r, hr, _, aux_sym_8407.image _, ?_, aux_sym_5404⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((aux_sym_6691 σ hσ).2 x hx))
      (analyticAt_id.prod ((aux_sym_6691 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := complex_lt_lem_15 aux_lem_13803 hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (aux_sym_6691 β hβ)
    obtain ⟨M, hM⟩ := (aux_sym_8407.image C).bddAbove
    refine ⟨|M|, fun u u1 aux_sym_8753 v aux_sym_6589 => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := aux_sym_5404 u (by linarith) v aux_sym_6589
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 aux_sym_8753).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem complex_analytic_lem_54 (f : aux_sym_6959 G → m) {v : complexDef_360 G} (aux_sym_6589 : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.aux_sym_5420 v aux_sym_6589) (f p)

theorem aux_lem_27802 (f : aux_sym_6959 G → m) {v : complexDef_360 G} (aux_sym_6589 : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : complexDef_360 G → complexDef_360 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := aux_lem_1818 _ _ v (complex_analytic_lem_54 U f aux_sym_6589) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact aux_sym_6589))

theorem aux_sym_1794 (fill : aux_sym_9078.mvpolyIdealComplexDef_48) (f : aux_sym_6959 G → m) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1))
    (hx : ∀ j, AuxNs1017 U.Ω (fun v p => U.x v (f p)) fun v => U.x v j) : ∃ P, mvpolyIdealComplexDef_7 U P := by
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, aux_sym_6589, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => complex_analytic_of_mvpoly_lem_9 (U.aux_sym_5420 y hy) b) hc aux_sym_6589 ?_
    filter_upwards [(complex_analytic_of_mvpoly_lem_9 (U.aux_sym_5420 v aux_sym_6589) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds aux_sym_6589] with y aux_sym_2778 y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left aux_sym_2778
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (aux_sym_6959 G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (aux_sym_6959 G)) _ pr rfl
    (aux_lem_8461 m _ _ (f ∘ e) pr (of_complex_lem_864 (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => of_complex_lem_46 (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := aux_lem_27802 U f hv1 hi
    refine aux_eq_zero_lem_472 (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, aux_sym_7206 P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, aux_sym_7206, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v aux_sym_6589 => ?_)
    rw [← ev]
    exact hP v aux_sym_6589
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.aux_sym_5420.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, aux_sym_6589, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v aux_sym_6589 (ball_subset_closedBall b)
    exact ⟨_, k, (U.aux_sym_940 γ hγ v aux_sym_6589).2⟩
  · rintro _ ⟨v, aux_sym_6589, rfl⟩ -
    let L : (Fin (Fintype.card (aux_sym_6959 G)) → ℂ) →L[ℂ] complexDef_360 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using aux_sym_6589)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.aux_sym_5420 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.aux_sym_5420 v aux_sym_6589).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', aux_sym_7635⟩ := U.aux_sym_8220 v aux_sym_6589
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at aux_sym_7635
    rw [d2.fderiv]
    intro a b k
    have aux_sym_5336 : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have aux_sym_5555 : L a = L b := aux_sym_7635 (by simp only [ContinuousLinearMap.comp_apply, aux_sym_5336])
    funext i
    simpa [L] using congrFun aux_sym_5555 (e i)

theorem aux_sym_5595 {P} (f : aux_sym_6959 G → m) (aux_sym_5944 : mvpolyIdealComplexDef_7 U P) (hc : IsPreconnected U.Ω) {v1} (hv1 : v1 ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v1)) {φ} (hφ : AnalyticOnNhd ℂ φ U.Ω)
    (hinv : ∀ γ ∈ U.Γ, ∀ v ∈ U.Ω, φ (auxDef_2809 γ v) = φ v) (ht : AuxNs5212 U φ) : AuxNs1017 U.Ω (fun v p => U.x v (f p)) φ := by
  choose R aux_sym_7579 hR using aux_sym_9447 aux_lem_24130 aux_lem_2800 aux_lem_29764 aux_lem_8461 aux_lem_29218 G m U P f aux_sym_5944
  obtain ⟨Q, hQ⟩ := aux_lem_2800 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [aux_sym_7579 j, j.elim])
  have aux_sym_3958 : ∀ p ∈ aux_sym_4316 U Q, aux_sym_9970 U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, aux_sym_8380, hT⟩ := aux_sym_5449 (aux_lem_8134 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : aux_sym_953 G (aux_sym_6959 G) Empty => p.2.1) (hφ _ (aux_sym_3958 p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (aux_sym_3958 p hp).2.1) fun β hβ => ht _ (aux_sym_196 G m _ Empty U Q _ β aux_sym_3958 hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) aux_sym_8380,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => aux_sym_7206 (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v aux_sym_6589 => complex_analytic_of_mvpoly_lem_7 (complex_analytic_lem_54 U f aux_sym_6589) (hφ v aux_sym_6589) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := aux_lem_27802 U f hv1 hi
  filter_upwards [a1, (complex_analytic_lem_54 U f hv1).continuousAt.eventually a2.eventually_nhds] with v aux_sym_8407 aux_sym_6691
  simp only [aux_sym_7206, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    aux_sym_6691.self_of_nhds.1.prod analyticAt_const, by simp only [aux_sym_8407], ?_⟩
  filter_upwards [aux_sym_6691, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact eq_zero_of_mvpoly_poly_lem_2 k this
  · exact j.elim

theorem aux_sym_3407 (fill : aux_sym_9078.mvpolyIdealComplexDef_48) : AuxNs1671.auxDef_6583 := by
  intro G m _ U P Λ φ aux_sym_5944 hc le aux_sym_4494 aux_sym_5420 inv ht
  obtain ⟨v, aux_sym_6589⟩ : U.Ω.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => aux_sym_5944.1.ne_top (Ideal.radical_eq_top.1 (by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), aux_sym_5944.2, e, Set.image_empty, MvPolynomial.vanishingIdeal_empty]))
  obtain ⟨f, hf⟩ := U.aux_sym_8220 v aux_sym_6589
  let V : AuxNs2909 G m := ⟨Λ, U.Ω, U.x, U.isOpen, fun γ h => U.aux_sym_8917 γ (le h), fun γ h => U.aux_sym_940 γ (le h), U.aux_sym_5420, U.aux_sym_8220, fun K k => by
    obtain ⟨K', a, b, c⟩ := U.proper K k
    refine ⟨⋃ q : U.Γ ⧸ Λ.subgroupOf U.Γ, auxDef_2809 (q.out⁻¹).1 '' K', Set.iUnion_subset fun q => Set.image_subset_iff.2 fun y h =>
      (U.aux_sym_940 _ (q.out⁻¹).2 y (a h)).1, isCompact_iUnion fun q => b.image_of_continuousOn fun y h =>
        ((aux_sym_4079 G y).2 _ (U.aux_sym_8917 _ (q.out⁻¹).2 y (a h))).1.continuousAt.continuousWithinAt, fun y h h' => ?_⟩
    obtain ⟨γ, i, j⟩ := c y h h'
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf U.Γ) ⟨γ, i⟩
    refine ⟨_, Λ.inv_mem s.2, Set.mem_iUnion.2 ⟨QuotientGroup.mk ⟨γ, i⟩, _, j, ?_⟩⟩
    rw [← (((aux_sym_4079 G y).2 γ (U.aux_sym_8917 γ i y h)).2.2.2 _).2, e]
    simp⟩
  let V' : AuxNs2909 G (Option m) := ⟨Λ, U.Ω, fun v o => o.elim (φ v) (U.x v), U.isOpen, V.aux_sym_8917, fun γ h y i =>
    ⟨(V.aux_sym_940 γ h y i).1, by rw [inv γ h y i, (U.aux_sym_940 γ (le h) y i).2]⟩, fun y i => analyticAt_pi_iff.2
      (Option.rec (aux_sym_5420 y i) (analyticAt_pi_iff.1 (U.aux_sym_5420 y i))), fun y i => (U.aux_sym_8220 y i).elim fun f h => ⟨some ∘ f, h⟩, fun K k =>
    (V.proper _ (k.image (continuous_pi fun j => continuous_apply (some j)))).imp fun _ h =>
      ⟨h.1, h.2.1, fun y i j => h.2.2 y i ⟨_, j, rfl⟩⟩⟩
  exact ⟨V', rfl, rfl, rfl, aux_sym_1794 V' fill (some ∘ f) hc aux_sym_6589 hf
    (Option.rec (aux_sym_5595 V f aux_sym_5944 hc aux_sym_6589 hf aux_sym_5420 inv ht) (aux_sym_9447 aux_lem_24130 aux_lem_2800 aux_lem_29764 aux_lem_8461 aux_lem_29218 G m U P f aux_sym_5944))⟩
end aux_sym_6671.aux_sym_298.P
