import Proofs.Convex.ConvexMvpolyMatrixDefs
import Proofs.Matrix.MatrixDetLinearMapEq20
import Proofs.Matrix.MatrixDetLinearMapNeZero4
import Proofs.Convex.ConvexMvpolyPoly8
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475
open aux_sym_9078 (aux_sym_5591 mvpolyComplexDistDef_12)
open aux_sym_2832.aux_sym_5475.P (of_complex_lem_864 of_complex_lem_46 eq_zero_of_mvpoly_poly_lem_2)

theorem aux_sym_9447 (aux_sym_8021 : complexFinsetDef_20) (aux_sym_10609 : mvpolyPolyComplexDef_3) (f1 : aux_sym_5369) (f2 : aux_sym_4354) (aux_sym_2616 : aux_sym_10335) : auxDef_11638 := by
  intro G m _ U P f aux_sym_5944 j
  rcases U.Ω.eq_empty_or_nonempty with h0 | h0
  · exact ⟨1, one_ne_zero, by simp [h0]⟩
  obtain ⟨s, s1, s2⟩ := (aux_sym_8021 _ m (MvPolynomial.zeroLocus ℂ P) id).1 (aux_sym_5944.2 ▸ h0.image _)
  let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
  have t1 : AuxNs5657 (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := of_complex_lem_864 s1 s.equivFin.symm
  have t2 : ∀ j, AuxNs1017 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
    of_complex_lem_46 (s2 j) s.equivFin.symm
  choose R aux_sym_7579 hR using t2
  obtain ⟨Q, hQ⟩ := aux_sym_10609 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [aux_sym_7579 j, j.elim])
  have aux_sym_1323 : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, aux_sym_7206 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    eq_zero_of_mvpoly_poly_lem_2 k (hR j z hz)
  obtain ⟨aux_sym_6643, σ, aux_sym_8407, aux_sym_6691⟩ := aux_sym_2616 G m _ U Q _ i (by
    simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) aux_sym_5944.2.subset aux_sym_1323 fun w hw => by
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
      t1 aux_sym_1323 w hw
    exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) aux_sym_7014, aux_sym_619⟩
  have le : s.card ≤ Fintype.card (aux_sym_6959 G) := by
    have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) aux_sym_6643) aux_sym_6643 :=
      (analyticAt_fst.comp aux_sym_8407).differentiableAt.hasFDerivAt
    have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.aux_sym_5420 _ aux_sym_6691.self_of_nhds.1.2.1) (i a)
      ).differentiableAt.hasFDerivAt
    have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) aux_sym_6643 d2 d1).unique
      ((hasFDerivAt_id aux_sym_6643).congr_of_eventuallyEq (aux_sym_6691.mono fun w hw => hw.2.2))
    have aux_sym_7635 : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) aux_sym_6643) := fun a b k => by
      have e1 := congrArg (fun L => L a) d3
      have e2 := congrArg (fun L => L b) d3
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
      rw [← e1, ← e2]
      exact congrArg _ k
    simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) aux_sym_6643).toLinearMap) aux_sym_7635
  obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (aux_sym_6959 G)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
  obtain ⟨T, aux_sym_8380, hT⟩ := (f2 m _ P i aux_sym_5944.1 t1 fun j => ⟨R j, aux_sym_7579 j, hR j⟩).2
    fun a => MvPolynomial.X ((k a).elim j f)
  refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => aux_sym_8380
    (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
      (map_zero _).symm)), fun v aux_sym_6589 => ?_⟩
  have aux_sym_7014 := (MvPolynomial.mem_zeroLocus_iff.1 (aux_sym_5944.2.superset ⟨v, aux_sym_6589, rfl⟩)) _ hT
  rw [aux_sym_7206, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← aux_sym_7014,
    MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
  congr 2
  funext a
  rcases h : k a with _ | p <;> simp [h]

variable {D : AuxStruct54} {c : AuxStruct68 D} {M : ℕ}
theorem aux_sym_9876 {f f' : aux_sym_3583 D.n ℝ → ℂ} (h : f ∈ D.aux_sym_4913) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.aux_sym_4913 :=
  ⟨h.1.imp fun _ x => ⟨x.1, fun y hy => (e y hy).trans (x.2 y hy)⟩, h.2.imp fun _ x => x.imp fun _ z y hy => e y hy ▸ z y hy⟩
theorem AuxNs2921.aux_sym_283 {a ρ aux_sym_4952 aux_sym_2464} (h : AuxNs2921 c M a ρ aux_sym_4952 aux_sym_2464) (γ : D.aux_sym_5807 M) {v} (aux_sym_6589 : v ∈ c.Ω) : c.pt (a γ v) = aux_sym_47 γ.1 (c.pt v) := by
  rw [(h.1 γ v).1, (c.bij.2 _ (aux_sym_9507.aux_sym_9938 (aux_sym_9507.aux_lem_7335 γ.2) (c.bij.1 v aux_sym_6589).1)).2.1]
theorem AuxStruct68.co (c : AuxStruct68 D) {v} (aux_sym_6589 : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v aux_sym_6589).1).2.2, (c.bij.1 v aux_sym_6589).2]
theorem compact_le_of_continuous_lem {A κ : Type} [TopologicalSpace A] [T2Space A] [Fintype κ] {K : Set A} (hK : IsCompact K) {f : A → κ → ℂ}
    (hf : ContinuousOn f K) (𝒰 : Finset κ) (C : ℝ) : IsCompact {p ∈ K | ∀ k ∈ 𝒰, ‖f p‖ ≤ C * ‖f p k‖} :=
  hK.of_isClosed_subset (hf.preimage_isClosed_of_isClosed (t := {x : κ → ℂ | ∀ k ∈ 𝒰, ‖x‖ ≤ C * ‖x k‖}) hK.isClosed (by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun k _ => isClosed_le (by fun_prop) (by fun_prop))) fun _ h => h.1
theorem ne_zero_of_complex_norm_lem {κ : Type} [Fintype κ] {x : κ → ℂ} {C : ℝ} {k : κ} (h : ‖x‖ ≤ C * ‖x k‖) (n : x ≠ 0) : x k ≠ 0 := fun e =>
  n (norm_le_zero_iff.1 (by rwa [e, norm_zero, mul_zero] at h))
theorem norm_iff_of_complex_lem {κ : Type} [Fintype κ] {x y : κ → ℂ} (p : aux_sym_5591 x y) {C : ℝ} {k : κ} : ‖y‖ ≤ C * ‖y k‖ ↔ ‖x‖ ≤ C * ‖x k‖ := by
  obtain ⟨s, hs, rfl⟩ := p
  rw [norm_smul, Pi.smul_apply, norm_smul, mul_left_comm, mul_le_mul_iff_right₀ (norm_pos_iff.2 hs)]
theorem norm_le_lem_292 (c : AuxStruct68 D) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} {T 𝒰 : Finset κ} (hT : T ∈ 𝒯)
    (s : T ⊆ 𝒰) (C : ℝ) {a : D.AuxNs3719} {Θ} (e : a.Ext M θ 𝒯 Θ) (n : ∀ p ∈ closedBall 0 1 ×ˢ (D.co D.y₀ '' a.K), Θ p ≠ 0) :
    ∃ R : ℝ, ∀ y ∈ a.set, (∀ k ∈ 𝒰, ‖θ y‖ ≤ C * ‖θ y k‖) → ‖y‖ ≤ R := by
  obtain ⟨e1, e2, η, aux_sym_5940, aux_sym_7858⟩ := e
  obtain ⟨B, hB⟩ := a.aux_sym_2926
  obtain ⟨b, hb⟩ := (compact_le_of_continuous_lem ((isCompact_closedBall _ _).prod (a.aux_sym_1588.1.image_of_continuousOn
    ((((continuous_const.matrix_mulVec continuous_id).comp_continuousOn c.aux_sym_5420.2).congr
      fun y hy => (c.bij.2 y hy).2.2.symm).mono a.aux_sym_1588.2))) e1.continuousOn 𝒰 C).exists_bound_of_continuousOn
    (f := fun p j => (p.1 j)⁻¹) (continuousOn_pi.2 fun j => ContinuousOn.inv₀ (by fun_prop) fun p hp z =>
      Finset.prod_ne_zero_iff.2 (fun k hk => ne_zero_of_complex_norm_lem (hp.2 k (s hk)) (n p hp.1)) (e2 p hp.1 T hT ⟨j, z⟩))
  refine ⟨B + ∑ j, M * b / 2 * ‖fun i => (a.N j i : ℝ)‖, fun y ⟨t, t0, x, hx, tr⟩ h => ?_⟩
  have M0 : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have aux_sym_8639 : ∀ j, ‖aux_sym_9078.ex (I * t j / (2 * M))‖ = Real.exp (-(Real.pi * (t j / M))) := fun j => by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    rw [← Complex.norm_exp_ofReal, aux_sym_9078.ex]
    congr 2
    push_cast
    field_simp
    simp
  have p := (aux_sym_7858 x hx).self_of_nhdsWithin (a.aux_sym_1588.2 hx) _ y (fun j => by simpa using (neg_neg_of_pos aux_sym_5940).trans_le (t0 j)) tr
  have k := hb _ ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (aux_sym_8639 j).trans_le
    (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le (div_nonneg (t0 j) M0.le))))), x, hx, rfl⟩,
    fun k hk => (norm_iff_of_complex_lem p).1 (h k hk)⟩
  refine (norm_le_add_norm_add y _).trans (add_le_add (hB t t0 x hx y tr) (norm_sum_le_of_le _ fun j _ => ?_))
  have aux_sym_5336 := (norm_le_pi_norm _ j).trans k
  rw [norm_inv, aux_sym_8639, ← Real.exp_neg, neg_neg] at aux_sym_5336
  have aux_sym_5555 := Real.add_one_le_exp (Real.pi * (t j / M))
  have aux_sym_3657 := le_mul_of_one_le_left (div_nonneg (t0 j) M0.le) (one_le_two.trans Real.two_le_pi)
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (t0 j) zero_le_two)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ((div_le_iff₀' M0).1 (by linarith)) zero_le_two) (norm_nonneg _)

theorem aux_sym_7565 {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯} (hB : D.Base M θ 𝒯)
    (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω) {c₀ : κ} {v} (aux_sym_6589 : v ∈ c.Ω) (h0 : θ (c.pt v) c₀ ≠ 0) :
    ∃ f : Fin c.N → κ, Function.Injective (fderiv ℂ (fun y p => aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt y) (f p)) v) := by
  classical
  obtain ⟨aux_sym_9255, -, -, inj, -⟩ := c.op
  have hR : ∀ k, DifferentiableAt ℂ (fun y => aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt y) k) v := fun k =>
    ((hA k v aux_sym_6589).div (hA c₀ v aux_sym_6589) h0).differentiableAt
  obtain ⟨f, hf⟩ := complex_eq_zero_lem_53
    (fun k => (fderiv ℂ (fun y => aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt y) k) v : (Fin c.N → ℂ) →ₗ[ℂ] ℂ)) fun z hz => by
      obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 ((show ContinuousAt (fun t : ℂ => v + t • z) 0 by
        fun_prop).eventually (aux_sym_9255.mem_nhds (by simpa using aux_sym_6589)))
      have m : ∀ t ∈ ball (0 : ℂ) 1, v + t • (ε : ℂ) • z ∈ c.Ω := fun t ht => by
        rw [smul_smul]
        refine hε _ (mem_ball_zero_iff.2 ?_)
        rw [norm_mul, Complex.norm_of_nonneg ε0.le]
        exact mul_lt_of_lt_one_left ε0 (mem_ball_zero_iff.1 ht)
      replace hz : ∀ k, fderiv ℂ (fun y => aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt y) k) v ((ε : ℂ) • z) = 0 := fun k => by
        rw [map_smul]; exact smul_eq_zero_of_right _ (hz k)
      refine (smul_eq_zero.1 (?_ : (ε : ℂ) • z = 0)).resolve_left (ofReal_ne_zero.2 ε0.ne')
      generalize (ε : ℂ) • z = w at m hz
      by_contra aux_sym_6643
      have d : ∀ s, HasDerivAt (fun t : ℂ => v + t • w) w s := fun s => by
        simpa using ((hasDerivAt_id s).smul_const w).const_add v
      have h_step_10505 : ∀ i s, HasDerivAt (fun t : ℂ => (c.B *ᵥ (v + t • w)) i) ((c.B *ᵥ w) i) s := fun i s => by
        simpa [mulVec_add, mulVec_smul] using ((hasDerivAt_id s).mul_const ((c.B *ᵥ w) i)).const_add ((c.B *ᵥ v) i)
      refine aux_sym_6643 (inj (funext fun i => ((h_step_10505 i 0).congr_of_eventuallyEq (mem_of_superset (ball_mem_nhds 0 one_pos)
        fun t ht => congrFun (c.co (m t ht)) i)).deriv.symm.trans ((hB.aux_sym_8220 (fun t => c.pt (v + t • w)) ⟨fun i t ht =>
          (h_step_10505 i t).differentiableAt.differentiableWithinAt.congr (fun s hs => congrFun (c.co (m s hs)) i)
            (congrFun (c.co (m t ht)) i), fun t ht => (c.bij.1 _ (m t ht)).1, 1 / 2, by norm_num, fun e => aux_sym_6643 ?_⟩
          (fderiv ℂ (fun y => θ (c.pt y) c₀) v w / θ (c.pt v) c₀) (fun k => ?_) i).trans (by simp))))
      · have := congrArg c.cd e
        rw [(c.bij.1 _ (m _ (by norm_num))).2, (c.bij.1 _ (m _ (by norm_num))).2] at this
        simpa using this
      · have h3 : (fun y => θ (c.pt y) k) =ᶠ[𝓝 v] (fun y => aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt y) k) * fun y => θ (c.pt y) c₀ :=
          ((hA c₀ v aux_sym_6589).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        refine ((hA k v aux_sym_6589).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (d 0) (by simp)).deriv.trans ?_
        rw [h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v aux_sym_6589).differentiableAt]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hz, zero_smul, add_zero]
        unfold aux_sym_9078.F.aux_sym_138
        ring
  refine ⟨f, ?_⟩
  rw [fderiv_pi fun p => hR (f p)]
  exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p

theorem aux_lem_286 (hc : Lie.aux_sym_8163) : auxDef_9827 := by
  intro aux_sym_7554 aux_sym_2362 aux_sym_5355 D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ _ θ 𝒯 hM hB T hT 𝒰 h_step_34083 c₀ hc₀
  classical
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  obtain ⟨aux_sym_9255, h_step_8070, -⟩ := c.op
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (aux_sym_5811 _).1 (hB.aux_sym_5811 k).1
  have aux_sym_7565 := fun v => aux_sym_7565 (v := v) (c₀ := c₀) hB hA
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, θ (c.pt v) k) c.Ω := fun v aux_sym_6589 =>
    Finset.analyticAt_fun_prod _ fun k _ => hA k v aux_sym_6589
  have eΩ : c.Ω ∩ c.pt ⁻¹' complexFinsetProdDef_5 D.X θ 𝒰 = {v ∈ c.Ω | ∏ k ∈ 𝒰, θ (c.pt v) k ≠ 0} :=
    Set.ext fun v => and_congr_right fun aux_sym_6589 => and_iff_right (c.bij.1 v aux_sym_6589).1
  have aux_sym_8036 : ∀ v ∈ c.Ω ∩ c.pt ⁻¹' complexFinsetProdDef_5 D.X θ 𝒰, θ (c.pt v) c₀ ≠ 0 := fun v aux_sym_6589 => Finset.prod_ne_zero_iff.1 aux_sym_6589.2.2 _ hc₀
  have pr : ∀ γ, ∀ v ∈ c.Ω, aux_sym_5591 (θ (c.pt v)) (θ (c.pt (a γ v))) := fun γ v aux_sym_6589 =>
    (hB.sep _ (c.bij.1 v aux_sym_6589).1 _ (c.bij.1 _ ((h₁ v aux_sym_6589).2 γ).1).1).2 ⟨γ.1, γ.2, aux_sym_6690.aux_sym_283 γ aux_sym_6589⟩
  refine ⟨⟨⊤, c.Ω ∩ c.pt ⁻¹' complexFinsetProdDef_5 D.X θ 𝒰, fun v => aux_sym_8103 θ c₀ 𝒰 (c.pt v), eΩ ▸ isOpen_iff_mem_nhds.2 fun v aux_sym_6589 =>
      Filter.Eventually.and (aux_sym_9255.mem_nhds aux_sym_6589.1) ((hπ v aux_sym_6589.1).continuousAt.eventually_ne aux_sym_6589.2), fun _ _ _ aux_sym_6589 => aux_sym_6589.1,
    fun γ _ v aux_sym_6589 => ?_, fun v aux_sym_6589 => analyticAt_pi_iff.2 ?_,
    fun v aux_sym_6589 => (aux_sym_7565 v aux_sym_6589.1 (aux_sym_8036 v aux_sym_6589)).elim fun f hf => ⟨fun p => some (f p), hf⟩, fun K hK => ?_⟩, rfl, rfl, rfl,
    fun v aux_sym_6589 v' hv' h => ?_, eΩ ▸ aux_sym_7554 _ _ _ aux_sym_9255 h_step_8070 hπ, fun h0 => ?_, fun v aux_sym_6589 => aux_sym_7565 v aux_sym_6589.1 (aux_sym_8036 v aux_sym_6589)⟩
  · rw [aux_eq_lem_5262 γ aux_sym_6589.1]
    obtain ⟨h3, h4⟩ := prod_ne_zero_of_complex_finset_lem c₀ 𝒰 (pr γ v aux_sym_6589.1)
    exact ⟨⟨((h₁ v aux_sym_6589.1).2 γ).1, (c.bij.1 _ ((h₁ v aux_sym_6589.1).2 γ).1).1, h3 aux_sym_6589.2.2⟩, h4⟩
  · rintro (_ | k)
    exacts [((hA c₀ v aux_sym_6589.1).pow _).div (hπ v aux_sym_6589.1) aux_sym_6589.2.2, (hA k v aux_sym_6589.1).div (hA c₀ v aux_sym_6589.1) (aux_sym_8036 v aux_sym_6589)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨𝒞, fin, aux_sym_5928, low⟩ := hB.low
    choose! b hb using fun a ha => (low a ha).elim fun Θ x => norm_le_lem_292 c hM hT h_step_34083 ((2 + R) ^ (𝒰.card + 1)) x.1 x.2
    obtain ⟨b₀, aux_sym_8407⟩ := (fin.image b).bddAbove
    have sub : c.cd '' (closedBall 0 b₀ ∩ D.X) ⊆ c.Ω := by rintro _ ⟨y, hy, rfl⟩; exact (c.bij.2 y hy.2).1
    refine ⟨_, fun v aux_sym_6589 => ⟨sub aux_sym_6589.1, (c.bij.1 v (sub aux_sym_6589.1)).1, Finset.prod_ne_zero_iff.2 fun k hk =>
      ne_zero_of_complex_norm_lem (aux_sym_6589.2 k hk) (hB.model.ne _ (c.bij.1 v (sub aux_sym_6589.1)).1)⟩, compact_le_of_continuous_lem (f := fun v => θ (c.pt v))
      (((isCompact_closedBall 0 b₀).inter_right (hc _ _ _ D.mem).2.2.2.1).image_of_continuousOn
        (c.aux_sym_5420.2.mono Set.inter_subset_right)) (continuousOn_pi.2 fun k => (hA k).continuousOn.mono sub) 𝒰
      ((2 + R) ^ (𝒰.card + 1)), fun v aux_sym_6589 hx => ?_⟩
    obtain ⟨γ, hγ, q, hq, m⟩ := aux_sym_5928 _ aux_sym_6589.2.1
    have le : ∀ k ∈ 𝒰, ‖θ (c.pt (a ⟨γ, hγ⟩ v))‖ ≤ (2 + R) ^ (𝒰.card + 1) * ‖θ (c.pt (a ⟨γ, hγ⟩ v)) k‖ := fun k hk =>
      (norm_iff_of_complex_lem (pr _ v aux_sym_6589.1)).2 (((norm_card_le_of_complex_lem_24 hc₀ aux_sym_6589.2).2 k hk).trans (by gcongr; exact hR _ hx))
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [aux_eq_lem_5262 _ aux_sym_6589.1]
    exact ⟨⟨_, ⟨mem_closedBall_zero_iff.2 ((hb q hq _ m (aux_sym_6690.aux_sym_283 ⟨γ, hγ⟩ aux_sym_6589.1 ▸ le)).trans (aux_sym_8407 ⟨q, hq, rfl⟩)),
      aux_sym_9507.aux_sym_9938 (aux_sym_9507.aux_lem_7335 hγ) aux_sym_6589.2.1⟩, (aux_sym_6690.1 ⟨γ, hγ⟩ v).1.symm⟩, le⟩
  · obtain ⟨γ, hγ, h1⟩ := (hB.sep _ aux_sym_6589.2.1 _ hv'.2.1).1 ⟨θ (c.pt v') c₀ / θ (c.pt v) c₀,
      div_ne_zero (aux_sym_8036 _ hv') (aux_sym_8036 _ aux_sym_6589), funext fun k => by
        have h3 : θ (c.pt v) k / _ = θ (c.pt v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (aux_sym_8036 _ hv')]⟩
    refine ⟨⟨γ, hγ⟩, trivial, ?_⟩
    rw [aux_eq_lem_5262 _ aux_sym_6589.1]
    exact ((aux_sym_6690.1 ⟨γ, hγ⟩ v).1.trans ((congrArg c.cd h1).symm.trans (c.bij.1 v' hv'.1).2)).symm
  · obtain ⟨v0, aux_sym_10642 : v0 ∈ c.Ω ∩ c.pt ⁻¹' complexFinsetProdDef_5 D.X θ 𝒰⟩ := h0
    obtain ⟨P, hP, aux_sym_5944, hiff⟩ := (aux_sym_2362 _ _ D.X θ 𝒰 _ hc₀).2 (fun x hx0 => hB.model.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ hc₀⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
        Finset.prod_ne_zero_iff.1 hx0 _ (h_step_34083 hk)⟩) D.X ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, aux_sym_10642.2.1⟩, by
        rintro _ _ ⟨𝒴, h_step_6930, rfl⟩ ⟨𝒵, h_step_26978, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn y' hy' => ⟨hy', fun Φ' h_step_43071 => ?_⟩
        obtain ⟨y, hy, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ y ≠ 0 := by
          by_contra h
          exact hn ⟨hy, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ aux_sym_9078.F.aux_sym_4243 θ, AnalyticOnNhd ℂ (fun v => Ψ (c.pt v)) c.Ω := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v aux_sym_6589
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v aux_sym_6589) Q
        have := (han Φ' (h_step_26978 h_step_43071)).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_8070.isPreconnected (c.bij.2 y hy).1 (by
          filter_upwards [aux_sym_9255.mem_nhds (c.bij.2 y hy).1, (han Φ (h_step_6930 hΦ) _ (c.bij.2 y hy).1).continuousAt.eventually_ne
            (by rwa [(c.bij.2 y hy).2.1])] with v h1 h2
          exact ((hU (c.bij.1 v h1).1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' h_step_43071) (c.bij.2 y' hy').1
        rw [← (c.bij.2 y' hy').2.1]
        exact this⟩ ⟨_, aux_sym_10642.2.1, aux_sym_10642.2⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨y, hy, rfl⟩ := aux_sym_5944 hz
      exact ⟨c.cd y, ⟨(c.bij.2 y hy.1).1, by rwa [Set.mem_preimage, (c.bij.2 y hy.1).2.1]⟩,
        congrArg (aux_sym_8103 θ c₀ 𝒰) (c.bij.2 y hy.1).2.1⟩
    · rintro _ ⟨v, aux_sym_6589, rfl⟩
      exact (hiff _ aux_sym_6589.2).2 aux_sym_6589.2.1
end aux_sym_6671.aux_sym_298
