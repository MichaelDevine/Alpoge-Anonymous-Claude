import Mathlib
import Proofs.Derivation.DerivationMvpolyMatrix46
import Proofs.LinearMap.LinearMapComplexAnalytic2
import Proofs.MvPolynomial.MvpolyMatrixDet53
import Proofs.MvPolynomial.MvpolyMatrixDet14
import Proofs.Scheme.SchemeMvpolyMatrixDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662.GL.SchemeMvpolyNs5

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL

theorem analytic_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E →ₗ[ℂ] ℂ) {u : ℂ → E} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem complex_analytic_lem_98 {aux_sym_4937 ℓ : ℕ} (j : Fin aux_sym_4937) {u : ℂ → X aux_sym_4937 ℓ} {w : ℂ} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := analytic_lem_2 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin aux_sym_4937 → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

theorem mvpoly_eval_eq_of_complex_lem_3 {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem complex_eventually_eq_of_continuous_lem_2 {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra aux_sym_8036
  exact h2 ⟨h1, aux_sym_8036⟩

theorem mvpoly_poly_eq_lem_59 {n : ℕ} (j : aux_sym_10343 n) (c : aux_sym_10343 n → ℂ) (P : MvPolynomial (aux_sym_10343 n) ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (mvpolyComplexCoeffDef_15 j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold mvpolyComplexCoeffDef_15
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c i)) ^ μ i = Polynomial.C (∏ i ∈ Finset.univ.erase j, c i ^ μ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi), map_pow]
  have h2 : ∏ i ∈ Finset.univ.erase j, c i ^ (Finsupp.update μ j 0) i =
      ∏ i ∈ Finset.univ.erase j, c i ^ μ i :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, if_pos rfl, Finsupp.update_apply, if_pos rfl, pow_zero, one_mul,
    Polynomial.algebraMap_eq, mul_left_comm, ← Polynomial.C_mul, mul_comm,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ j = P.degreeOf j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

end

end aux_sym_2662.GL.SchemeMvpolyNs5

namespace aux_sym_2662.GL

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL.SchemeMvpolyNs5

theorem aux_lem_8663 : aux_sym_2662.GL.aux_sym_2249 := by
  intro D T N S g Λ Pm aux_sym_2504 hF
  obtain ⟨C, hz⟩ := hF.linear_map_complex_fld
  filter_upwards [hF.encode, hz] with m h_step_14687 h_step_9658
  obtain ⟨h_step_3633, aux_sym_1056, hζ, -⟩ := h_step_9658
  intro x hx y hy hy0 aux_sym_398 hnc hH
  have hx' : aux_sym_2504.emb m x ∈ aux_sym_2504.aux_sym_8053 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (aux_sym_2504.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  choose H h_step_8519 h_step_10615 using hH
  have hA : ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ y s := hy.eventually_analyticAt
  have hR : ∀ᶠ s in 𝓝 (0 : ℂ), matrixDetComplexDef_11 D (aux_sym_2504.aux_sym_3966 m (y s)) (aux_sym_2504.zeta m (y s)) := by
    filter_upwards [ht.eventually (h_step_14687 _ hx'), aux_sym_398] with s h1 h2
    exact h1 h2.1 h2.2
  have h_step_6760 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ p : aux_sym_10343 D.n × aux_sym_10343 D.n,
      MvPolynomial.eval ![aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) p.1, aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) p.2] (H p.1 p.2) = 0 :=
    Filter.eventually_all.2 fun p => h_step_10615 p.1 p.2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and (hR.and h_step_6760))
  have aux_sym_8036 : ∃ s ∈ Metric.ball (0 : ℂ) ε, aux_sym_2504.zeta m (y s) ≠ x.1 := by
    by_contra hcon
    push Not at hcon
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, hcon⟩)
  obtain ⟨s0, hs0, h_step_40026⟩ := aux_sym_8036
  have h_step_54435 : 0 < ε / 2 := by linarith
  set r : ℂ := ((ε / 2 : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = ε / 2 := by rw [hr, Complex.norm_real, Real.norm_of_nonneg h_step_54435.le]
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hrn
    linarith
  have hmem : ∀ w ∈ Metric.ball (0 : ℂ) 2, r * w ∈ Metric.ball (0 : ℂ) ε := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, hrn]
    nlinarith [norm_nonneg w]
  have hyA : ∀ w ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ (fun w => y (r * w)) w := fun w hw =>
    AnalyticAt.comp (g := y) (f := fun w => r * w) (hball _ (hmem w hw)).1
      (analyticAt_const.mul analyticAt_id)
  have h_step_18726 : aux_sym_2504.zeta m (y (r * 0)) = x.1 := by rw [mul_zero, hy0, hF.fld_2360 m x hx]
  refine ⟨fun w => aux_sym_2504.aux_sym_3966 m (y (r * w)), fun w => aux_sym_2504.zeta m (y (r * w)), ?_, ?_, h_step_18726, ?_, ?_, ?_⟩
  · intro i a b w hw
    have e : (fun w => aux_sym_2504.aux_sym_3966 m (y (r * w)) i a b) = fun w =>
        (aux_sym_2504.aux_sym_6713 m (i, a, b) : ℂ) + ((T m : ℝ) : ℂ) * (y (r * w)).1 (aux_sym_2504.eg (i, a, b)) :=
      funext fun w => hF.fld_787 m _ (i, a, b)
    rw [e]
    exact analyticAt_const.add (analyticAt_const.mul (complex_analytic_lem_98 _ (hyA w hw)))
  · intro i w hw
    have e : (fun w => aux_sym_2504.zeta m (y (r * w)) i) = fun w => h_step_3633 i + ((LinearMap.proj i).comp aux_sym_1056) (y (r * w)) := by
      funext w
      rw [hζ]
      rfl
    rw [e]
    exact analyticAt_const.add (analytic_lem_2 _ (hyA w hw))
  · refine ⟨s0 / r, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right, norm_div, hrn]
      rw [Metric.mem_ball, dist_zero_right] at hs0
      rw [div_lt_iff₀ h_step_54435]
      linarith
    · show aux_sym_2504.zeta m (y (r * (s0 / r))) ≠ aux_sym_2504.zeta m (y (r * 0))
      rw [mul_div_cancel₀ _ hr0, h_step_18726]
      exact h_step_40026
  · intro w hw
    exact (hball _ (hmem w hw)).2.1
  · intro i i' a b a' b'
    exact ⟨H (i, a, b) (i', a', b'), h_step_8519 _ _, fun w hw => (hball _ (hmem w hw)).2.2 ((i, a, b), (i', a', b'))⟩

end

end aux_sym_2662.GL

namespace aux_sym_2662.GL

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL.SchemeMvpolyNs5

theorem aux_lem_9296 : aux_sym_2662.GL.aux_sym_10071 := by
  intro aux_sym_4670 D T N S g Λ Pm aux_sym_2504 k h_step_42819 hT h_step_46734 hF hLc S' hS' aux_sym_9862 h_step_9502
  set aux_sym_9461 := Finset.univ.image h_step_42819 with h_step_35628
  have h_step_7040 : ∀ᶠ m in aux_sym_10496, ∀ j : aux_sym_10343 D.n, j ∉ aux_sym_9461 → ((Pm j m).vars ⊆ insert j aux_sym_9461 ∧
      ∀ x ∈ S m, MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ aux_sym_9461
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := aux_sym_9862
  obtain ⟨m, h1, h2, h3, h4, h5, aux_sym_10106⟩ := ((aux_sym_4670 D T N S g Λ Pm aux_sym_2504 hF).and (h_step_46734.and (h_step_7040.and
    (h_step_9502.and (hcard.and (aux_lem_23657 D T N S g Λ Pm aux_sym_2504 hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have h_step_23790 := hS' m hx'
  unfold AuxNs223.aux_sym_8053 at h_step_23790
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h_step_23790
  obtain ⟨y, hyA, hy0, h_step_33282, h_step_31420⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x)) with hc
  have hcx : c = complexDef_554 (g m x) := by rw [hc, hF.fld_887 m x hx]; rfl
  have h_step_10731 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ aux_sym_9461, aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y u)) e = c e := by
    filter_upwards [h_step_31420] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.fld_787, hF.fld_787]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_step_1308 : ∀ e : aux_sym_10343 D.n, ∀ᶠ u in 𝓝 (0 : ℂ), aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y u)) e = c e := by
    intro e
    by_cases he : e ∈ aux_sym_9461
    · exact h_step_10731.mono fun u hu => hu e he
    · obtain ⟨h_step_11800, hlc⟩ := h3 e he
      have h_step_15077 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with h_step_49587
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_step_15077
        rw [← hcx, ← mvpoly_poly_eq_lem_59, ← h_step_49587, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y u)) e) 0 := by
        have : (fun u => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y u)) e) =
            fun u => (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (aux_sym_2504.eg e) :=
          funext fun u => hF.fld_787 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have aux_sym_5102 : ∀ᶠ u in 𝓝 (0 : ℂ), aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y u)) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_step_31420, h_step_10731] with u hu aux_sym_5952
        obtain ⟨i0, aux_sym_8999⟩ := hF.mvpoly_eval_fld_2 e
        have h0 : MvPolynomial.eval (aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y u))) (Pm e m) = 0 := by
          rw [← aux_sym_8999]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, h_step_49587, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply mvpoly_eval_eq_of_complex_lem_3
        intro i hi
        rcases Finset.mem_insert.1 (h_step_11800 hi) with h | h
        · subst h
          simp
        · by_cases h_step_15621 : i = e
          · subst h_step_15621
            simp
          · simp only [if_neg h_step_15621, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (aux_sym_5952 i h).symm
      have := complex_eventually_eq_of_continuous_lem_2 hφc (Polynomial.finite_setOfPred_isRoot hQ) aux_sym_5102
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have aux_sym_8786 : ∀ᶠ u in 𝓝 (0 : ℂ), aux_sym_2504.aux_sym_3966 m (y u) = aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_step_1308] with u hu
    funext i
    ext a b
    exact hu (i, a, b)
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact h_step_31420.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_step_17688 := aux_sym_10106 x hx y hyc hy0 ((h_step_31420.and (aux_sym_8786.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.fld_2360 m x hx]⟩)
    apply h_step_33282
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => aux_sym_2504.emb m x) h_step_17688]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, aux_sym_8786.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

end

end aux_sym_2662.GL

namespace aux_sym_2662.GL.SchemeMvpolyNs5

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL

theorem eq_of_finsupp_lem_9 {n : ℕ} (j : aux_sym_10343 n) {μ ν : aux_sym_10343 n →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : aux_sym_10343 n →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem ne_zero_of_mvpoly_complex_lem_5 {n : ℕ} (j : aux_sym_10343 n) {G : MvPolynomial (aux_sym_10343 n) ℂ} (hG : G ≠ 0) :
    mvpolyComplexCoeffDef_15 j G ≠ 0 := by
  have aux_sym_8036 : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨aux_sym_3731, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support aux_sym_8036 (fun μ => μ j)
  have hd : aux_sym_3731 j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : aux_sym_3731 ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun q => q.coeff (Finsupp.update aux_sym_3731 j 0)) h0
  unfold mvpolyComplexCoeffDef_15 at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single aux_sym_3731, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine eq_of_finsupp_lem_9 j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem subset_of_mvpoly_complex_lem {n : ℕ} (j : aux_sym_10343 n) (G : MvPolynomial (aux_sym_10343 n) ℂ) :
    (mvpolyComplexCoeffDef_15 j G).vars ⊆ G.vars.erase j := by
  unfold mvpolyComplexCoeffDef_15
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun μ hμ => ?_
  have hμs := (Finset.mem_filter.1 hμ).1
  by_cases hc : G.coeff μ = 0
  · rw [hc, map_zero]
    simp
  · rw [MvPolynomial.vars_monomial hc, Finsupp.support_update_zero]
    intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨μ, hμs, hi.2⟩⟩

theorem mvpoly_le_of_complex_lem_14 {n : ℕ} (j : aux_sym_10343 n) (G : MvPolynomial (aux_sym_10343 n) ℂ) :
    (mvpolyComplexCoeffDef_15 j G).totalDegree ≤ G.totalDegree := by
  unfold mvpolyComplexCoeffDef_15
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

end

end aux_sym_2662.GL.SchemeMvpolyNs5

namespace aux_sym_2662.GL

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL.SchemeMvpolyNs5

theorem aux_lem_15660 : aux_sym_2662.GL.mvpolyComplexFinsetDef_7 := by
  intro h_step_41889 D T N S g k aux_sym_9461 hT h_step_46734 aux_sym_9862 h_step_22743 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_step_22743
  let aux_sym_2664 : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j aux_sym_9461 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (complexDef_554 (g m x)) G = 0
  let aux_sym_1905 : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ := fun j m =>
    if h : j ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 j m G then h.2.choose else 0
  have h_step_40784 : ∀ j, j ∉ aux_sym_9461 → ∀ᶠ m in aux_sym_10496, aux_sym_2664 j m (aux_sym_1905 j m) := by
    intro j hj
    have aux_sym_5952 : mvpolyComplexEventuallyDef_16 δ S g (insert j aux_sym_9461) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine aux_sym_5952.mono fun m hm => ?_
    have hh : j ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 j m G := ⟨hj, hm⟩
    simp only [aux_sym_1905, dif_pos hh]
    exact hh.2.choose_spec
  have aux_sym_8921 : ∀ e m, (aux_sym_1905 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 e m G
    · simp only [aux_sym_1905, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [aux_sym_1905, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option (aux_sym_10343 D.n) → finsetDef_114 (X D.n 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ aux_sym_9461 →
        MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ aux_sym_9461 ∧
        MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m)) = 0
  have hcov : ∀ᶠ m in aux_sym_10496, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ aux_sym_9461 → MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_step_25745, hF⟩ := h_step_41889 (X D.n 0) T hT.1 S (Option (aux_sym_10343 D.n)) F aux_sym_9862 hcov
  refine ⟨S', hsub, h_step_25745, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨aux_sym_1905, δ, hδ, aux_sym_8921, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ aux_sym_9461
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ aux_sym_9461 ∧ ∃ G, aux_sym_2664 e m G) := fun h => h.1 he
        simp only [aux_sym_1905, dif_neg hh, map_zero]
      · exact (h_step_40784 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (h_step_40784 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ aux_sym_9461
    · exfalso
      have h_step_27478 : S' = fun _ => (∅ : Finset (X D.n 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_step_27478] at h_step_25745
      exact finset_of_tendsto_filter_lem T hT.1 h_step_25745
    · refine ⟨δ, (h_step_40784 j hj).mono fun m hm => ?_⟩
      refine ⟨mvpolyComplexCoeffDef_15 j (aux_sym_1905 j m), ne_zero_of_mvpoly_complex_lem_5 j hm.1, ?_, (mvpoly_le_of_complex_lem_14 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := subset_of_mvpoly_complex_lem j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

end

end aux_sym_2662.GL

namespace aux_sym_2662.GL.SchemeMvpolyNs5

noncomputable section

open Filter Topology

theorem complex_analytic_of_mvpoly_lem_9 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (P : MvPolynomial σ ℂ) {φ : E → σ → ℂ} {x : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x) :
    AnalyticAt ℂ (fun v => MvPolynomial.eval (φ v) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hφ i)

def mvpolyIdealComplexDef_9 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
    (x0 : E) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0}
  zero_mem' := Filter.Eventually.of_forall fun v => by simp
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG] with v h1 h2
    simp [h1, h2]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF] with v h1
    simp [h1]

theorem mvpoly_eventually_iff_of_complex_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ mvpolyIdealComplexDef_9 φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem of_complex_analytic_lem_9 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (mvpolyIdealComplexDef_9 φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [mvpoly_eventually_iff_of_complex_lem] at h
    obtain ⟨v, aux_sym_6589⟩ := h.exists
    simp at aux_sym_6589
  · intro F G hFG
    rw [mvpoly_eventually_iff_of_complex_lem] at hFG ⊢
    rw [mvpoly_eventually_iff_of_complex_lem]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have h_step_6099 : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have h_step_17416 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v aux_sym_6589 => complex_analytic_of_mvpoly_lem_9 F (hball v aux_sym_6589).1
    have h_step_35693 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v aux_sym_6589 => complex_analytic_of_mvpoly_lem_9 G (hball v aux_sym_6589).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset h_step_6099 fun v aux_sym_6589 => ?_
      by_contra hG
      have h_step_32086 : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (h_step_35693 v aux_sym_6589).continuousAt.eventually_ne hG
      have h_step_33782 : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [h_step_32086, Metric.isOpen_ball.mem_nhds aux_sym_6589] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have h_step_12015 := h_step_17416.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected aux_sym_6589 h_step_33782
      exact hF (Filter.mem_of_superset h_step_6099 fun u hu => h_step_12015 hu)

theorem mvpoly_complex_ne_zero_of_analytic_lem {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    {P Q : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPa : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, a s] P = 0)
    (hQb : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, b s] Q = 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![a s, b s] H = 0 := by
  by_contra hcon
  push Not at hcon
  let φ : ℂ → Fin 3 → ℂ := fun s => ![s, a s, b s]
  have hφ : ∀ i, AnalyticAt ℂ (fun s => φ s i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact ha
    · exact hb
  let I := mvpolyIdealComplexDef_9 φ 0
  have hIp : I.IsPrime := of_complex_analytic_lem_9 hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have aux_sym_1068 : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have h_step_41134 : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have h_step_55918 : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← h_step_41134, MvPolynomial.aeval_rename]
    rfl
  let h_step_6593 : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have aux_sym_6778 : Transcendental ℂ h_step_6593 := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval h_step_6593 p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, aux_sym_1068, mvpoly_eventually_iff_of_complex_lem] at hp0
    have h2 : ∀ s, MvPolynomial.eval (φ s) (Polynomial.aeval (MvPolynomial.X 0) p) = p.eval s := by
      intro s
      have h3 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) (φ s)) (MvPolynomial.X 0) p
      rw [MvPolynomial.aeval_X] at h3
      show (MvPolynomial.aeval (R := ℂ) (φ s)) _ = _
      rw [← h3, Polynomial.coe_aeval_eq_eval]
      rfl
    have hpa : AnalyticOnNhd ℂ (fun s => p.eval s) Set.univ := fun s _ =>
      (Polynomial.differentiable p).analyticAt s
    have hz := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (hp0.mono fun s hs => by
        show Polynomial.eval s p = 0
        rw [← h2 s]
        exact hs)
    exact Polynomial.funext fun r => by simpa using hz (Set.mem_univ r)
  have h_step_42871 : M.Indep {h_step_6593} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 aux_sym_6778
  have aux_sym_446 : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {h_step_6593} := by
    intro c j R hc hR h_step_52087
    by_cases hcs : c = h_step_6593
    · rw [hcs]
      exact M.subset_closure {h_step_6593} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {h_step_6593}) := by
      intro aux_sym_7472
      let gg : Fin 2 → (insert c {h_step_6593} : Set A) := ![⟨h_step_6593, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro aux_sym_7635 aux_sym_4725 h
        fin_cases aux_sym_7635 <;> fin_cases aux_sym_4725
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := aux_sym_7472.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {h_step_6593} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {h_step_6593} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, h_step_55918, aux_sym_1068, mvpoly_eventually_iff_of_complex_lem]
        refine h_step_52087.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have aux_sym_8854 : IsAlgebraic (Algebra.adjoin ℂ (id '' {h_step_6593})) c := by
      by_contra h
      exact hnot ⟨h_step_42871, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at aux_sym_8854
    exact aux_sym_8854
  have hα := aux_sym_446 α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := aux_sym_446 β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have aux_sym_9871 : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, h_step_55918, aux_sym_1068, mvpoly_eventually_iff_of_complex_lem] at hH
    by_contra h_step_8519
    exact hcon H h_step_8519 (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have aux_sym_8036 : α ≠ β := fun h => by
    have := aux_sym_9871.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have h_step_18865 : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact aux_sym_9871.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [h_step_18865.eRk_eq_encard, Set.encard_pair aux_sym_8036]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {h_step_6593}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {h_step_6593} := M.eRk_closure_eq _
      _ ≤ ({h_step_6593} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

end

end aux_sym_2662.GL.SchemeMvpolyNs5

namespace aux_sym_2662.GL.SchemeMvpolyNs5

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL

theorem complex_analytic_of_linear_map_lem_2 {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem complex_analytic_of_norm_lem_8 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {aux_sym_4937 ℓ : ℕ} (j : Fin aux_sym_4937)
    {u : W → X aux_sym_4937 ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := complex_analytic_of_linear_map_lem_2 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin aux_sym_4937 → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this

variable {D : AuxStruct249} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : AuxNs274 D.n 0} {g : AuxNs2351 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ} {aux_sym_2504 : AuxNs223 D}

theorem complex_analytic_lem_103 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : aux_sym_2504.Spec T N S g Λ Pm)
    (m : ℕ) {u : W → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : aux_sym_10343 D.n) :
    AnalyticAt ℂ (fun s => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (u s)) e) w := by
  have aux_sym_2758 : (fun s => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (u s)) e) =
      fun s => (aux_sym_2504.aux_sym_6713 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (aux_sym_2504.eg e) :=
    funext fun s => hF.fld_787 m _ e
  rw [aux_sym_2758]
  exact analyticAt_const.add (analyticAt_const.mul (complex_analytic_of_norm_lem_8 _ hu))

theorem mvpoly_aeval_of_complex_lem_4 {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem mvpoly_aeval_of_complex_lem_2 {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact mvpoly_aeval_of_complex_lem_4 ψ z P

theorem eq_zero_of_mvpoly_complex_lem_19 {n k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {h_step_42819 : Fin k → aux_sym_10343 n}
    (hinj : Function.Injective h_step_42819) (aux_sym_4746 base : aux_sym_10343 n → ℂ) {h_step_43361 : (Fin k → ℂ) → aux_sym_10343 n → ℂ}
    (aux_sym_5952 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      h_step_43361 v (h_step_42819 i) = aux_sym_4746 (h_step_42819 i) + ((T' : ℝ) : ℂ) * (base (h_step_42819 i) + v i))
    {F : MvPolynomial (aux_sym_10343 n) ℂ} (h_step_11800 : F.vars ⊆ Finset.univ.image h_step_42819)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (h_step_43361 v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → aux_sym_10343 n → ℂ := fun v e =>
    if h : ∃ i, h_step_42819 i = e then aux_sym_4746 e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (h_step_42819 i) = aux_sym_4746 (h_step_42819 i) + ((T' : ℝ) : ℂ) * (base (h_step_42819 i) + v i) := by
    intro v i
    have h : ∃ i', h_step_42819 i' = h_step_42819 i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have h_step_43093 : ∀ (a b : aux_sym_10343 n → ℂ), (∀ i, a (h_step_42819 i) = b (h_step_42819 i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply mvpoly_eval_eq_of_complex_lem_3
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (h_step_11800 he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply complex_analytic_of_mvpoly_lem_9
    intro e
    by_cases h : ∃ i, h_step_42819 i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have aux_sym_398 : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [aux_sym_5952, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact h_step_43093 _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) aux_sym_398
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have h_step_13276 : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (h_step_42819 i) - aux_sym_4746 (h_step_42819 i)) / ((T' : ℝ) : ℂ) - base (h_step_42819 i)
  have hva : ∀ i, a (h_step_42819 i) = w va (h_step_42819 i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (h_step_42819 i) - aux_sym_4746 (h_step_42819 i)) h_step_13276
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [h_step_43093 a (w va) hva]
  exact hz (Set.mem_univ va)

theorem mvpoly_complex_ne_zero_of_finset_lem (hF : aux_sym_2504.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_42819 : Fin k → aux_sym_10343 D.n) (hinj : Function.Injective h_step_42819) (y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ)
    (v : Fin k → ℂ)
    (h_step_31420 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_42819 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_42819) ∧
      MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0)
    (e : aux_sym_10343 D.n) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) e] P = 0 := by
  classical
  set aux_sym_9461 := Finset.univ.image h_step_42819 with h_step_35628
  set c := aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (aux_sym_2504.emb m x)) with hc
  have hcx : c = complexDef_554 (g m x) := by rw [hc, hF.fld_887 m x hx]; rfl
  let β : aux_sym_10343 D.n → ℂ := fun e' =>
    if h : ∃ i, h_step_42819 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_step_42819 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_step_42819 i' = h_step_42819 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have aux_sym_5952 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ aux_sym_9461, aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) e' = c e' + β e' * s := by
    filter_upwards [h_step_31420] with s hs
    intro e' aux_sym_7719
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 aux_sym_7719
    rw [hc, hF.fld_787, hF.fld_787, hs.2 i, hβ]
    ring
  by_cases he : e ∈ aux_sym_9461
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [aux_sym_5952] with s hs
      simp [hs e he]
  · obtain ⟨h_step_11800, hlc⟩ := hLc e he
    let ψ : aux_sym_10343 D.n → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [mvpoly_aeval_of_complex_lem_4, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← mvpoly_poly_eq_lem_59, h1, Polynomial.coeff_zero]
    · filter_upwards [h_step_31420, aux_sym_5952] with s hs hJs
      rw [mvpoly_aeval_of_complex_lem_2]
      obtain ⟨i0, aux_sym_8999⟩ := hF.mvpoly_eval_fld_2 e
      rw [← hs.1 i0, aux_sym_8999]
      apply mvpoly_eval_eq_of_complex_lem_3
      intro e' aux_sym_7719
      rcases Finset.mem_insert.1 (h_step_11800 aux_sym_7719) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem complex_eventually_eq_of_mvpoly_lem (hF : aux_sym_2504.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_42819 : Fin k → aux_sym_10343 D.n) (hinj : Function.Injective h_step_42819) (Θ : (Fin k → ℂ) → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_step_23845 : Θ 0 = aux_sym_2504.emb m x)
    (h_step_17337 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, aux_sym_2504.f i m (Θ v) = 0) ∧
      aux_sym_2504.h m (Θ v) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
      ∀ i, (Θ v).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_42819 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_42819) ∧
      MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0)
    (h_step_17658 : ∃ (h_step_3633 : Fin D.n → ℂ) (aux_sym_1056 : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
      ∀ x, aux_sym_2504.zeta m x = h_step_3633 + aux_sym_1056 x)
    (h_step_21335 : ∀ y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ, AnalyticAt ℂ y 0 → y 0 = aux_sym_2504.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧ aux_sym_2504.h m (y s) = aux_sym_2504.h m (aux_sym_2504.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), aux_sym_2504.zeta m (y s) = x.1) →
      (∀ e e' : aux_sym_10343 D.n, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) e, aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (y s)) e'] H = 0) →
      AuxNs4853 D.aux_sym_4881 D.a D.aux_sym_1951 x.1)
    (hnA : ¬ AuxNs4853 D.aux_sym_4881 D.a D.aux_sym_1951 x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), aux_sym_2504.zeta m (Θ v) = x.1 := by
  obtain ⟨h_step_3633, aux_sym_1056, hζ⟩ := h_step_17658
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_step_17337)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), aux_sym_2504.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, aux_sym_6589, aux_sym_6080⟩ := hex
  let y : ℂ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs aux_sym_6589 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = aux_sym_2504.emb m x := by simp [y, h_step_23845]
  have aux_sym_8385 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_step_31420 := aux_sym_8385.eventually h_step_17337
  have h_step_20301 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_step_21335 y (hyA 0 h_step_20301) hy0 (h_step_31420.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro aux_sym_1439
    have h_step_19002 : AnalyticOnNhd ℂ (fun s => aux_sym_2504.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => aux_sym_2504.zeta m (y s)) = fun s => h_step_3633 + aux_sym_1056 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (complex_analytic_of_linear_map_lem_2 aux_sym_1056 (hyA s hs))
    have h_step_12015 := h_step_19002.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h_step_20301 aux_sym_1439
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply aux_sym_6080
    have := h_step_12015 h1
    simpa [y] using this
  · intro e e'
    have h_step_47089 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, aux_sym_2504.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + s * v i := by
      filter_upwards [h_step_31420] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := mvpoly_complex_ne_zero_of_finset_lem hF m x hx k h_step_42819 hinj y v h_step_47089 hLc e
    obtain ⟨Q, hQ, hQe⟩ := mvpoly_complex_ne_zero_of_finset_lem hF m x hx k h_step_42819 hinj y v h_step_47089 hLc e'
    exact mvpoly_complex_ne_zero_of_analytic_lem (complex_analytic_lem_103 hF m (hyA 0 h_step_20301) e) (complex_analytic_lem_103 hF m (hyA 0 h_step_20301) e') hP hQ hPe hQe

end

end aux_sym_2662.GL.SchemeMvpolyNs5

namespace aux_sym_2662.GL.SchemeMvpolyNs5

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL

def aux_sym_1354 (D : AuxStruct249) (z : Fin D.n → ℂ) (i : Fin D.n) : MvPolynomial (aux_sym_10343 D.n) ℂ :=
  MvPolynomial.X (i, 0, 0) * MvPolynomial.C (z (D.a i)) + MvPolynomial.X (i, 0, 1) -
    MvPolynomial.C (z i) * (MvPolynomial.X (i, 1, 0) * MvPolynomial.C (z (D.a i)) +
      MvPolynomial.X (i, 1, 1))

variable {D : AuxStruct249} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : AuxNs274 D.n 0} {g : AuxNs2351 D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : aux_sym_10343 D.n → ℕ → MvPolynomial (aux_sym_10343 D.n) ℂ} {aux_sym_2504 : AuxNs223 D}

theorem mvpoly_complex_eq_zero_of_analytic_lem (hF : aux_sym_2504.Spec T N S g Λ Pm) (m : ℕ) (x : X D.n 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_42819 : Fin k → aux_sym_10343 D.n) (hinj : Function.Injective h_step_42819) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_step_23845 : Θ 0 = aux_sym_2504.emb m x)
    (h_step_17337 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, aux_sym_2504.f i m (Θ v) = 0) ∧
      aux_sym_2504.h m (Θ v) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
      ∀ i, (Θ v).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i)
    (aux_sym_1439 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), aux_sym_2504.zeta m (Θ v) = x.1)
    (h_step_14687 : ∀ᶠ x'' in 𝓝 (aux_sym_2504.emb m x), (∀ i, aux_sym_2504.f i m x'' = 0) →
      aux_sym_2504.h m x'' = aux_sym_2504.h m (aux_sym_2504.emb m x) → matrixDetComplexDef_11 D (aux_sym_2504.aux_sym_3966 m x'') (aux_sym_2504.zeta m x'')) :
    (mvpolyIdealComplexDef_9 (fun v => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v))) 0).IsPrime ∧
    (∀ e, Pm e m ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v))) 0) ∧
    (∀ F : MvPolynomial (aux_sym_10343 D.n) ℂ, F.vars ⊆ Finset.univ.image h_step_42819 →
      F ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v))) 0 → F = 0) ∧
    (∀ i, aux_sym_1354 D x.1 i ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v))) 0) ∧
    (∀ F ∈ mvpolyIdealComplexDef_9 (fun v => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v))) 0,
      MvPolynomial.eval (complexDef_554 (g m x)) F = 0) := by
  refine ⟨of_complex_analytic_lem_9 fun e => complex_analytic_lem_103 hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, aux_sym_8999⟩ := hF.mvpoly_eval_fld_2 e
    rw [mvpoly_eventually_iff_of_complex_lem]
    filter_upwards [h_step_17337] with v aux_sym_6589
    show MvPolynomial.eval (aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v))) (Pm e m) = 0
    rw [← aux_sym_8999]
    exact aux_sym_6589.1 i0
  · intro F h_step_33782 h_step_6425
    refine eq_zero_of_mvpoly_complex_lem_19 hTm hinj (fun e => (aux_sym_2504.aux_sym_6713 m e : ℂ)) (fun e => (aux_sym_2504.emb m x).1 (aux_sym_2504.eg e))
      ?_ h_step_33782 h_step_6425
    filter_upwards [h_step_17337] with v aux_sym_6589
    intro i
    show aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v)) (h_step_42819 i) = (aux_sym_2504.aux_sym_6713 m (h_step_42819 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i)
    rw [hF.fld_787, aux_sym_6589.2.2 i]
  · intro i
    rw [mvpoly_eventually_iff_of_complex_lem]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (aux_sym_2504.emb m x)) := by
      rw [← h_step_23845]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_step_17337, aux_sym_1439, ht.eventually h_step_14687] with v aux_sym_6589 hz hA
    have hM := ((hA aux_sym_6589.1 aux_sym_6589.2.1).2 i).2.2.1
    rw [hz] at hM
    show MvPolynomial.eval (aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ v))) (aux_sym_1354 D x.1 i) = 0
    simp only [aux_sym_1354, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, aux_sym_9850]
    linear_combination hM
  · intro F h_step_6425
    have h0 : MvPolynomial.eval (aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (Θ 0))) F = 0 := (mvpoly_eventually_iff_of_complex_lem.1 h_step_6425).self_of_nhds
    rw [h_step_23845, hF.fld_887 m x hx] at h0
    exact h0

end

end aux_sym_2662.GL.SchemeMvpolyNs5

namespace aux_sym_2662.GL

noncomputable section

open Filter Topology aux_sym_2662.F aux_sym_2662.GL.SchemeMvpolyNs5

theorem aux_lem_18572 : aux_sym_2662.GL.aux_sym_1732 := by
  intro aux_sym_6163 aux_sym_4670 h_step_41889 D T N S g Λ Pm aux_sym_2504 k h_step_42819 δ hk hinj hT h_step_46734 hF hLc hδ aux_sym_8921 S' hS' aux_sym_9862 h_step_9502
  classical
  set aux_sym_9461 := Finset.univ.image h_step_42819 with h_step_35628
  have h_step_7040 : ∀ᶠ m in aux_sym_10496, ∀ j : aux_sym_10343 D.n, j ∉ aux_sym_9461 → ((Pm j m).vars ⊆ insert j aux_sym_9461 ∧
      ∀ x ∈ S m, MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ aux_sym_9461
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.linear_map_complex_fld
  have hz' : ∀ᶠ m in aux_sym_10496, ∃ (h_step_3633 : Fin D.n → ℂ) (aux_sym_1056 : X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
      ∀ x, aux_sym_2504.zeta m x = h_step_3633 + aux_sym_1056 x :=
    hz.mono fun m hm => by
      obtain ⟨h_step_3633, aux_sym_1056, h1, -⟩ := hm
      exact ⟨h_step_3633, aux_sym_1056, h1⟩
  let h_step_9304 : ℕ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ → (Fin k → ℂ) → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ := fun m x' =>
    if h : linearMapComplexAnalyticDef_5 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819) m x' then h.choose else fun _ => x'
  let pc : ℕ → X aux_sym_2504.aux_sym_4937 aux_sym_2504.ℓ → Ideal (MvPolynomial (aux_sym_10343 D.n) ℂ) := fun m x' =>
    mvpolyIdealComplexDef_9 (fun v => aux_sym_9850 (aux_sym_2504.aux_sym_3966 m (h_step_9304 m x' v))) 0
  have h_step_14192 : AuxNs3941 (aux_sym_2504.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have aux_sym_2202 : ∀ᶠ m in aux_sym_10496, ∀ x ∈ aux_sym_2504.pull S S' m,
      (pc m (aux_sym_2504.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (aux_sym_2504.emb m x)) ∧
      (∀ F : MvPolynomial (aux_sym_10343 D.n) ℂ, F.vars ⊆ aux_sym_9461 → F ∈ pc m (aux_sym_2504.emb m x) → F = 0) ∧
      (∀ i, aux_sym_1354 D x.1 i ∈ pc m (aux_sym_2504.emb m x)) ∧
      (∀ F ∈ pc m (aux_sym_2504.emb m x), MvPolynomial.eval (complexDef_554 (g m x)) F = 0) := by
    filter_upwards [aux_sym_4670 D T N S g Λ Pm aux_sym_2504 hF, h_step_46734, h_step_7040, h_step_9502, hF.encode, hz'] with m h1 h2 h3 h4 h5 aux_sym_10106
    intro x hx
    obtain ⟨hxS, h_step_2869⟩ := Finset.mem_filter.1 hx
    have aux_sym_6491 : linearMapComplexAnalyticDef_5 aux_sym_2504.f aux_sym_2504.h (aux_sym_2504.eg ∘ h_step_42819) m (aux_sym_2504.emb m x) := h4 _ h_step_2869
    have hΘ : h_step_9304 m (aux_sym_2504.emb m x) = aux_sym_6491.choose := by simp only [h_step_9304, dif_pos aux_sym_6491]
    have hs := aux_sym_6491.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_step_37854, h_step_25133⟩ := hs
    have h_step_18394 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, aux_sym_2504.f i m (h_step_9304 m (aux_sym_2504.emb m x) v) = 0) ∧
        aux_sym_2504.h m (h_step_9304 m (aux_sym_2504.emb m x) v) = aux_sym_2504.h m (aux_sym_2504.emb m x) ∧
        ∀ i, (h_step_9304 m (aux_sym_2504.emb m x) v).1 (aux_sym_2504.eg (h_step_42819 i)) = (aux_sym_2504.emb m x).1 (aux_sym_2504.eg (h_step_42819 i)) + v i :=
      h_step_25133.mono fun v aux_sym_6589 => ⟨aux_sym_6589.1, aux_sym_6589.2.1, fun i => by
        have := congrFun aux_sym_6589.2.2 i
        simpa using this⟩
    have h_step_42433 : ∀ j, j ∉ aux_sym_9461 → (Pm j m).vars ⊆ insert j aux_sym_9461 ∧
        MvPolynomial.eval (complexDef_554 (g m x)) (mvpolyComplexCoeffDef_15 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have aux_sym_1439 := complex_eventually_eq_of_mvpoly_lem hF m x hxS k h_step_42819 hinj (h_step_9304 m (aux_sym_2504.emb m x)) hA h_step_37854 h_step_18394 h_step_42433 aux_sym_10106
      (h1 x hxS) (h2 x hxS).2
    have hx' : aux_sym_2504.emb m x ∈ aux_sym_2504.aux_sym_8053 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact mvpoly_complex_eq_zero_of_analytic_lem hF m x hxS k h_step_42819 hinj hTm (h_step_9304 m (aux_sym_2504.emb m x)) hA h_step_37854 h_step_18394 aux_sym_1439 (h5 _ hx')
  have hne' : ∀ᶠ m in aux_sym_10496, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := aux_sym_9862
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial (aux_sym_10343 D.n) ℂ)) := fun m =>
    (aux_sym_2504.pull S S' m).image fun x => pc m (aux_sym_2504.emb m x)
  have hcard : ∀ᶠ m in aux_sym_10496, (Ps m).card ≤ δ ^ (4 * D.n) := by
    filter_upwards [aux_sym_2202, h_step_7040, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have h_step_23790 := hS' m hx'
    unfold AuxNs223.aux_sym_8053 at h_step_23790
    obtain ⟨x0, h_step_15470, -⟩ := Finset.mem_image.1 h_step_23790
    refine aux_sym_6163 D.n aux_sym_9461 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, aux_sym_8921 j m⟩
      intro h0
      have h_step_51736 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 h_step_15470
      rw [h_step_51736]
      simp [mvpolyComplexCoeffDef_15]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_step_33782 h_step_6425 => hp3 F h_step_33782 h_step_6425⟩
  set K := δ ^ (4 * D.n) with hK
  let col : ℕ → X D.n 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (aux_sym_2504.emb m x))) K
  let aux_sym_6941 : Fin (K + 1) → finsetDef_114 (X D.n 0) := fun i m =>
    (aux_sym_2504.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in aux_sym_10496, ∀ x ∈ aux_sym_2504.pull S S' m, ∃ i, x ∈ aux_sym_6941 i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_step_7504 : aux_sym_6058 T (aux_sym_2504.pull S S') := by
    obtain ⟨η, hη, hc⟩ := aux_sym_9862
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (aux_sym_2504.pull S S' m).image (aux_sym_2504.emb m) := by
      intro x' hx'
      have h_step_23790 := hS' m hx'
      unfold AuxNs223.aux_sym_8053 at h_step_23790
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 h_step_23790
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_step_34577, hFi⟩ :=
    h_step_41889 (X D.n 0) T hT.1 (aux_sym_2504.pull S S') (Fin (K + 1)) aux_sym_6941 h_step_7504 hcov
  have h_step_10578 : ∀ᶠ m in aux_sym_10496, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_step_34577
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X D.n 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_step_34577, ?_, ?_⟩
  · filter_upwards [aux_sym_2202, h_step_46734, hcard, h_step_10578] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have h_step_17305 := hsub m hp0
    have hxS := h_step_14192 m hxP
    have h_step_11200 := h_step_14192 m h_step_17305
    have h_step_54988 : pc m (aux_sym_2504.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (aux_sym_2504.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ h_step_17305)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_step_54988), min_eq_left (hlt _ hm0)] at c1 c2
    have h_step_44515 : pc m (aux_sym_2504.emb m x) = pc m (aux_sym_2504.emb m (p0 m)) :=
      (List.idxOf_inj h_step_54988).1 (c1.trans c2.symm)
    obtain ⟨h_step_19553, -⟩ := hR _ h_step_11200
    obtain ⟨h_step_49067, h_step_47711⟩ := hR x hxS
    refine ⟨?_, h_step_47711⟩
    obtain ⟨hb, aux_sym_6395, aux_sym_5944⟩ := h_step_19553
    obtain ⟨h_step_18470, h_step_27304⟩ := h_step_49067.2.2
    refine ⟨hb, aux_sym_6395, h_step_18470, fun i' => ?_⟩
    obtain ⟨r1, r2, aux_sym_1252, -, -, aux_sym_9842⟩ := h_step_27304 i'
    obtain ⟨-, -, -, aux_sym_9620, -, aux_sym_3922⟩ := aux_sym_5944.2 i'
    refine ⟨r1, r2, aux_sym_1252, aux_sym_9620, ?_, fun hi => ⟨(aux_sym_9842 hi).1, (aux_sym_3922 hi).2⟩⟩
    have hmem := (hm x hxP).2.2.2.1 i'
    rw [h_step_44515] at hmem
    have h_step_6322 := (hm _ h_step_17305).2.2.2.2 _ hmem
    simp only [aux_sym_1354, map_add, map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, complexDef_554,
      aux_sym_9850, toC, toR, Matrix.map_apply, Complex.ofReal_intCast] at h_step_6322 ⊢
    linear_combination h_step_6322
  · filter_upwards [h_step_10578] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

end

end aux_sym_2662.GL
