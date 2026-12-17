import Proofs.MvPolynomial.MvpolyMatrixDet207
import Proofs.MvPolynomial.MvpolyPolyMatrixMem13
import Proofs.MvPolynomial.MvpolyMatrixLinIndepEq5
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq26

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298
open Matrix Complex Filter Topology Metric aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475 MvPolynomial
open aux_sym_2832.aux_sym_5475.P (eq_zero_of_mvpoly_poly_lem_2)

theorem of_complex_lem_564 {κ : Type} {n : ℕ} {P : Ideal (MvPolynomial κ ℂ)} {j : Fin n → κ} {q : MvPolynomial κ ℂ}
    (h : ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧
      aeval (Fin.cons q fun a => X (j a) : Fin (n + 1) → MvPolynomial κ ℂ) R ∈ P) :
    AuxNs1017 (zeroLocus ℂ P) (fun z => z ∘ j) fun z => eval z q := by
  obtain ⟨R, aux_sym_7579, h⟩ := h
  refine ⟨finSuccEquiv ℂ n R, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 aux_sym_7579, fun z hz => ?_⟩
  have aux_sym_7014 := mem_zeroLocus_iff.1 hz _ h
  rw [aux_sym_7206, ← eval_eq_eval_mv_eval', ← aux_sym_7014, comp_aeval_apply, aeval_eq_eval]
  congr 2
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp
theorem complex_analytic_eq_of_mvpoly_lem_2 (aux_sym_10609 : mvpolyPolyComplexDef_3) (f1 : aux_sym_5369) (aux_sym_2616 : aux_sym_10335) {G : AuxStruct92} {m d : Type} [Fintype m] [Fintype d] (U : AuxNs2909 G m)
    {P : Ideal (MvPolynomial m ℂ)} (aux_sym_5944 : zeroLocus ℂ P ⊆ U.x '' U.Ω) (i : d → m) (t1 : AuxNs5657 (zeroLocus ℂ P) fun z => z ∘ i)
    (t2 : ∀ j, AuxNs1017 (zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) : ∃ (aux_sym_6643 : d → ℂ) (σ : (d → ℂ) → complexDef_360 G),
    ∀ᶠ w in 𝓝 aux_sym_6643, AnalyticAt ℂ σ w ∧ σ w ∈ U.Ω ∧ U.x (σ w) ∈ zeroLocus ℂ P ∧ U.x (σ w) ∘ i = w := by
  choose R aux_sym_7579 hR using t2
  obtain ⟨Q, hQ⟩ := aux_sym_10609 _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [aux_sym_7579 j, j.elim])
  have aux_sym_1323 : ∀ z ∈ zeroLocus ℂ P, ∀ j, aux_sym_7206 (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
    let ⟨_, _, k⟩ := hQ (.inl j)
    eq_zero_of_mvpoly_poly_lem_2 k (hR j z hz)
  obtain ⟨aux_sym_6643, σ, aux_sym_8407, aux_sym_6691⟩ := aux_sym_2616 G m _ U Q _ i (by
    simp only [zeroLocus, Set.setOf_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) aux_sym_5944 aux_sym_1323 fun w hw => by
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ t1 aux_sym_1323 w hw
    exact ⟨z, zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus P) aux_sym_7014, aux_sym_619⟩
  exact ⟨aux_sym_6643, Prod.fst ∘ σ, ((analyticAt_fst.comp aux_sym_8407).eventually_analyticAt.and aux_sym_6691).mono fun w h => ⟨h.1, h.2.1.2.1, h.2.2⟩⟩
theorem eval_ne_zero_of_complex_finset_lem (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (f2 : aux_sym_4354) {A κ : Type} [Fintype κ] {Y W W' : Set A}
    {θ : A → κ → ℂ} {𝒯} (aux_sym_1403 : aux_sym_9078.F.AuxNs400 Y θ 𝒯) (hW : aux_sym_9078.F.auxDef_14139 Y (aux_sym_9078.F.aux_sym_4243 θ) W) (hW' : aux_sym_9078.F.aux_sym_223 Y (aux_sym_9078.F.aux_sym_4243 θ) W')
    {aux_sym_2778 : A} {c₀ : κ} {𝒰 : Finset κ} (s2 : c₀ ∈ 𝒰) (hy : aux_sym_2778 ∈ W ∩ complexFinsetProdDef_5 Y θ 𝒰) (ny : aux_sym_2778 ∉ W') :
    ∃ j : Fin (aux_sym_9078.F.dim Y (aux_sym_9078.F.aux_sym_4243 θ) W) → κ, AuxNs5657 (W ∩ complexFinsetProdDef_5 Y θ 𝒰) (fun x => aux_sym_9078.F.aux_sym_138 θ c₀ x ∘ j) ∧
      (∀ o, AuxNs1017 (W ∩ complexFinsetProdDef_5 Y θ 𝒰) (fun x => aux_sym_9078.F.aux_sym_138 θ c₀ x ∘ j) fun x => aux_sym_8103 θ c₀ 𝒰 x o) ∧
      ∃ R, R ≠ 0 ∧ ∀ x ∈ W ∩ complexFinsetProdDef_5 Y θ 𝒰, x ∈ W' → eval (aux_sym_9078.F.aux_sym_138 θ c₀ x ∘ j) R = 0 := by
  have nz : ∀ x ∈ complexFinsetProdDef_5 Y θ 𝒰, θ x c₀ ≠ 0 := fun x h => Finset.prod_ne_zero_iff.1 h.2 _ s2
  obtain ⟨k, G, hG, g1, g2⟩ : ∃ (k : ℕ) (G : MvPolynomial κ ℂ), G.IsHomogeneous k ∧ (∀ x ∈ W', eval (θ x) G = 0) ∧
      eval (θ aux_sym_2778) G ≠ 0 := by
    obtain ⟨T, hT, rfl⟩ := hW'
    by_contra z
    refine ny ⟨hy.2.1, fun f hf => by_contra fun h => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := hT hf
    exact z ⟨k, P, hP, fun u hu => hu.2 _ hf, h⟩
  have hr : ∀ x, eval (aux_sym_9078.F.aux_sym_138 θ c₀ x) G = (θ x c₀)⁻¹ ^ k * eval (θ x) G := fun x =>
    (congrArg (eval · G) (funext fun i => div_eq_inv_mul _ _)).trans (aux_sym_122.aux_sym_4595 hG _ _)
  have aux_sym_874 : ∀ x, eval (aux_sym_9078.F.aux_sym_138 θ c₀ x) (∏ k ∈ 𝒰, X k) = (∏ k ∈ 𝒰, θ x k) / θ x c₀ ^ 𝒰.card := fun x => by
    simp [aux_sym_9078.F.aux_sym_138, Finset.prod_div_distrib]
  have aux_sym_2030 : ∀ x ∈ complexFinsetProdDef_5 Y θ 𝒰, eval (aux_sym_9078.F.aux_sym_138 θ c₀ x) (∏ k ∈ 𝒰, X k) ≠ 0 := fun x h =>
    aux_sym_874 x ▸ div_ne_zero h.2 (pow_ne_zero _ (nz x h))
  have pr := (((aux_sym_5555 _ κ _ θ 𝒯 aux_sym_1403).2 c₀).1 W hW ⟨aux_sym_2778, hy.1, nz _ hy.2⟩).1
  have rk := (aux_sym_5336 κ _ pr).1
  rw [← (aux_sym_6806 _ κ _ θ 𝒯 aux_sym_1403).2 W c₀ hW ⟨aux_sym_2778, hy.1, nz _ hy.2⟩] at rk
  generalize aux_sym_9078.F.dim Y (aux_sym_9078.F.aux_sym_4243 θ) W = d at rk ⊢
  obtain ⟨j, hj⟩ := (rk d).1 le_rfl
  have aux_sym_7331 : ∀ x ∈ W ∩ complexFinsetProdDef_5 Y θ 𝒰, aux_sym_9078.F.aux_sym_138 θ c₀ x ∈ zeroLocus ℂ (aux_sym_9078.F.aux_sym_3151 θ c₀ W) := fun x a =>
    mem_zeroLocus_iff.2 fun p hp => mem_vanishingIdeal_iff.1 hp _ ⟨x, ⟨a.1, nz x a.2⟩, rfl⟩
  have t0 : AuxNs5657 (W ∩ complexFinsetProdDef_5 Y θ 𝒰) fun x => aux_sym_9078.F.aux_sym_138 θ c₀ x ∘ j := fun R h =>
    hj R ((pr.mem_or_mem (x := ∏ k ∈ 𝒰, X k) (mem_vanishingIdeal_iff.2 (by
      rintro _ ⟨x, a, rfl⟩
      obtain ⟨_, -, rfl⟩ := hW.1
      rw [aeval_eq_eval, map_mul, aux_sym_874, eval_rename]
      by_cases z : ∏ k ∈ 𝒰, θ x k = 0
      · rw [z, zero_div, zero_mul]
      · exact mul_eq_zero_of_right _ (h x ⟨a.1, a.1.1, z⟩)))).resolve_left fun e => aux_sym_2030 _ hy.2 (aux_sym_7331 _ hy _ e))
  have t2 : ∀ k, AuxNs1017 (zeroLocus ℂ (aux_sym_9078.F.aux_sym_3151 θ c₀ W)) (fun z => z ∘ j) fun z => z k := fun k => by
    obtain ⟨R, r⟩ := not_forall.1 fun h => d.not_succ_le_self ((rk _).2 ⟨Fin.cons k j, h⟩)
    have e : aeval (Fin.cons (X k) fun a => X (j a) : Fin (d + 1) → MvPolynomial κ ℂ) = rename (R := ℂ) (Fin.cons k j) :=
      algHom_ext fun a => by refine Fin.cases ?_ (fun a => ?_) a <;> simp
    simpa only [eval_X] using of_complex_lem_564 (q := X k) ⟨R, (not_imp.1 r).2, e ▸ (not_imp.1 r).1⟩
  obtain ⟨u1, aux_sym_8753⟩ := f2 κ d _ j pr (fun R h => t0 R fun x a => h _ (aux_sym_7331 x a)) t2
  refine ⟨j, t0, ?_, (u1 G fun e => mul_ne_zero (pow_ne_zero _ (inv_ne_zero (nz _ hy.2))) g2 ((hr _).symm.trans
    (aux_sym_7331 _ hy _ e))).imp fun R h => ⟨h.1, fun x a b => h.2 _ (aux_sym_7331 x a) (by rw [hr, g1 x b, mul_zero])⟩⟩
  rintro (_ | k)
  · obtain ⟨p, p0, hp⟩ := of_complex_lem_564 (j := j) (q := ∏ k ∈ 𝒰, X k) (aux_sym_8753 _)
    refine ⟨p.reverse, by simpa using p0, fun x a => ?_⟩
    let _ := invertibleOfNonzero (aux_sym_2030 x a.2)
    have := (Polynomial.eval₂_reverse_eq_zero_iff _ _ p).2 ((Polynomial.eval₂_eq_eval_map _).trans (hp _ (aux_sym_7331 x a)))
    beta_reduce at this
    rwa [invOf_eq_inv, aux_sym_874, inv_div, Polynomial.eval₂_eq_eval_map] at this
  · exact (t2 k).imp fun _ h => ⟨h.1, fun x a => h.2 _ (aux_sym_7331 x a)⟩
theorem eventually_nhds_ne_zero_of_mvpoly_lem {ι d E : Type} [Countable ι] [Nonempty ι] [Fintype d] [TopologicalSpace E] {aux_sym_6643 : d → ℂ} {p : (d → ℂ) → Prop}
    (h : ∀ᶠ w in 𝓝 aux_sym_6643, p w) {f : (d → ℂ) → E} {S : ι → Set E} (c : ∀ i, IsClosed (S i))
    (a : ∀ w, p w → ContinuousAt f w ∧ ∃ i, f w ∈ S i) {R : MvPolynomial d ℂ} (aux_sym_7579 : R ≠ 0) :
    ∃ w i, eval w R ≠ 0 ∧ ∀ᶠ v in 𝓝 w, p v ∧ f v ∈ S i := by
  obtain ⟨r, aux_sym_6612, b⟩ := nhds_basis_closedBall.eventually_iff.1 h
  obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416⟩, aux_sym_9490⟩ := (dense_iUnion_interior_of_closed (f := fun i => closedBall aux_sym_6643 r ∩ f ⁻¹' S i ∪ (ball aux_sym_6643 r)ᶜ)
    (fun i => (ContinuousOn.preimage_isClosed_of_isClosed (fun w m => (a w (b m)).1.continuousWithinAt) isClosed_closedBall
      (c i)).union isOpen_ball.isClosed_compl) (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
        by_cases m : w ∈ ball aux_sym_6643 r
        · exact (a w (b (ball_subset_closedBall m))).2.imp fun i k => .inl ⟨ball_subset_closedBall m, k⟩
        · exact ⟨Classical.arbitrary ι, .inr m⟩))).inter_open_nonempty (ball aux_sym_6643 r ∩ {w | eval w R ≠ 0})
    (isOpen_ball.inter (isOpen_ne_fun (MvPolynomial.continuous_eval R) continuous_const)) (by_contra fun e => aux_sym_7579
      (MvPolynomial.funext fun w => (congrFun ((AnalyticOnNhd.eval_mvPolynomial R).eq_of_eventuallyEq analyticOnNhd_const
        (mem_of_superset (ball_mem_nhds aux_sym_6643 aux_sym_6612) fun v m => by_contra fun z => e ⟨v, m, z⟩)) w).trans (map_zero _).symm))
  obtain ⟨i, k⟩ := Set.mem_iUnion.1 aux_sym_9490
  exact ⟨w, i, aux_sym_2416, mem_of_superset (inter_mem (isOpen_ball.mem_nhds aux_sym_3055) (mem_interior_iff_mem_nhds.1 k)) fun v m =>
    ⟨b (ball_subset_closedBall m.1), (m.2.resolve_right fun z => z m.1).2⟩⟩

theorem aux_decl_349 (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (aux_sym_10609 : mvpolyPolyComplexDef_3) (f1 : aux_sym_5369) (f2 : aux_sym_4354) (aux_sym_2616 : aux_sym_10335) (aux_sym_2362 : mvpolyIdealComplexDef_47) (aux_sym_6753 : auxDef_11976)
    (ub : aux_sym_9017) : G.auxDef_4329 := by
  intro D M κ _ θ 𝒯 hM h3 hB c' W W' c₀ V y hW hW' aux_sym_1793 h0 _ aux_sym_5928
  obtain ⟨c, hc⟩ := aux_sym_6753 D
  obtain ⟨a, ρ, aux_sym_4952, aux_sym_2464, aux_sym_6690, h₁, h₂⟩ := hc M
  obtain ⟨aux_sym_2778, hy1, ny⟩ := Set.not_subset.1 aux_sym_1793
  have x1 : aux_sym_2778 ∈ D.X := by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact hy1.1
  obtain ⟨T, hT, 𝒰, s1, s2, aux_sym_7098⟩ := aux_decl_429 hB.model x1 (h0 aux_sym_2778 x1 ny)
  obtain ⟨U, -, h_step_54887, hx, -⟩ := ub D c M a ρ aux_sym_4952 aux_sym_2464 h₁ h₂ aux_sym_6690 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨P, -, aux_sym_5944, hiff⟩ := (aux_sym_2362 _ _ D.X θ 𝒰 _ s2).2 (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨aux_sym_2778, hy1, aux_sym_7098⟩
  obtain ⟨j, t1, t2, R, aux_sym_7579, hR⟩ := eval_ne_zero_of_complex_finset_lem aux_sym_5336 aux_sym_5555 aux_sym_6806 f2 hB.model hW hW' s2 ⟨hy1, aux_sym_7098⟩ ny
  generalize aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W = d at j t1 t2 R aux_sym_7579 hR ⊢
  have hxp : ∀ v, U.x v = aux_sym_8103 θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  obtain ⟨aux_sym_6643, σ, b⟩ : ∃ (aux_sym_6643 : Fin d → ℂ) (σ : (Fin d → ℂ) → Fin c.N → ℂ), ∀ᶠ w in 𝓝 aux_sym_6643, AnalyticAt ℂ σ w ∧ σ w ∈ c.Ω ∧
      c.pt (σ w) ∈ W ∩ complexFinsetProdDef_5 D.X θ 𝒰 ∧ aux_sym_9078.F.aux_sym_138 θ c₀ (c.pt (σ w)) ∘ j = w := by
    obtain ⟨aux_sym_6643, σ, b⟩ := complex_analytic_eq_of_mvpoly_lem_2 aux_sym_10609 f1 aux_sym_2616 U (P := P) (fun z hz => by
      obtain ⟨x, h, rfl⟩ := aux_sym_5944 hz
      exact ⟨c.cd x, h_step_54887 ▸ ⟨(c.bij.2 x h.1).1, by rwa [Set.mem_preimage, (c.bij.2 x h.1).2.1]⟩,
        by rw [hxp, (c.bij.2 x h.1).2.1]⟩) (some ∘ j) (fun R h => t1 R fun x a => h (aux_sym_8103 θ c₀ 𝒰 x) ((hiff x a.2).2 a.1)) fun o =>
      (t2 o).imp fun _ h => ⟨h.1, fun z hz => by
        obtain ⟨x, k, rfl⟩ := aux_sym_5944 hz
        exact h.2 x ⟨(hiff x k).1 hz, k⟩⟩
    refine ⟨aux_sym_6643, σ, b.mono fun w h => ?_⟩
    have k := h_step_54887.subset h.2.1
    rw [hxp] at h
    exact ⟨h.1, k.1, ⟨(hiff _ k.2).1 h.2.2.1, k.2⟩, h.2.2.2⟩
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (aux_sym_5527 D.n) := Units.val_injective.countable
  obtain ⟨w, γ, aux_sym_3055, aux_sym_2416⟩ := eventually_nhds_ne_zero_of_mvpoly_lem b (f := fun w => c.pt (σ w)) (S := fun γ : D.aux_sym_5807 M => {x | aux_sym_47 γ.1⁻¹ x - y ∈ aux_sym_4713 V})
    (fun γ => (aux_sym_4713 V).closed_of_finiteDimensional.preimage ((continuous_const.matrix_mulVec continuous_id).sub
      continuous_const)) (fun w h => ⟨(c.aux_sym_5420.1 _ h.2.1).continuousAt.comp h.1.continuousAt, by
        obtain ⟨γ, k, x, m, e⟩ := aux_sym_5928 h.2.2.1.1
        exact ⟨⟨γ, k⟩, by rw [Set.mem_setOf_eq, e, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]; exact m.2⟩⟩) aux_sym_7579
  have aux_sym_9490 := aux_sym_2416.self_of_nhds.1
  have ev := (show Tendsto (w + ·) (𝓝 0) (𝓝 w) from (continuous_const.add continuous_id).tendsto' _ _ (add_zero w)).eventually aux_sym_2416
  obtain ⟨A, hA⟩ := c'.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c'.op.2.2.2.1)
  have aux_sym_8152 := fun v h => c'.bij.2 _ (c.bij.1 v h).1
  refine ⟨γ, γ.2, j, fun τ => c'.cd (c.pt (σ (w + τ))), (((A ∘ₗ c.B.mulVecLin).toContinuousLinearMap.analyticAt _).comp
    (AnalyticAt.comp_of_eq (f := (w + ·)) aux_sym_9490.1 (analyticAt_const.add analyticAt_id) (add_zero w))).congr
    (ev.mono fun τ h => ?_), ?_⟩
  · exact (congrArg A ((aux_sym_8152 _ h.1.2.1).2.2.trans (c.co h.1.2.1)).symm).trans (LinearMap.congr_fun hA _)
  simp only [add_zero, (aux_sym_8152 _ aux_sym_9490.2.1).2.1]
  refine ⟨(aux_sym_8152 _ aux_sym_9490.2.1).1, fun k => aux_sym_3055 (aux_sym_9490.2.2.2 ▸ hR _ aux_sym_9490.2.2.1 k), ev.mono fun τ h => ?_⟩
  rw [(aux_sym_8152 _ h.1.2.1).2.1]
  exact ⟨⟨h.1.2.2.1.1, _, ⟨aux_sym_122.aux_sym_7798 (aux_sym_9507.aux_lem_7335 (inv_mem γ.2)) h.1.2.2.1.2.1, h.2⟩, by
    rw [← aux_sym_122.aux_sym_10662, mul_inv_cancel, aux_sym_122.aux_sym_324]⟩, fun i => (congrFun h.1.2.2.2 i).trans
      (congrArg (· + τ i) (congrFun aux_sym_9490.2.2.2 i).symm)⟩

end aux_sym_6671.aux_sym_298
