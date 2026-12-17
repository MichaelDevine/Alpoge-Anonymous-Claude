import Proofs.Scheme.SchemeIntermediateFieldMatrix
import Proofs.MvPolynomial.MvpolyMatrixSubmodule49
import Proofs.MvPolynomial.MvpolyPolyMatrix217

set_option autoImplicit false
noncomputable section
open aux_sym_4729.F
namespace aux_sym_6671.aux_sym_122.M
open Matrix Complex MvPolynomial
open aux_sym_9078 (aux_sym_5591 AuxNs1460 mvpolyComplexDistDef_12 aux_sym_6188 ex)
open aux_sym_6671.L
theorem aux_lem_7405 (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_5791 : aux_sym_6671.F.aux_sym_10759) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (alg : auxDef_9491) : auxDef_6795 := by
  rintro D M κ _ θ 𝒯 m0 aux_sym_9946 b
  have aux_sym_1254 : ∀ U y, D.aux_sym_7570 U y → aux_sym_108 D.L D.y₀ U = D.aux_sym_179 U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, auxDef_13998 D M S ↔ ∃ U y, D.aux_sym_7570 U y ∧ S = aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← aux_sym_1254 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [aux_sym_1254 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (aux_sym_10256 D ⊥ p (aux_lem_18342 hp)).2.2.2.2.1
  have le : ∀ U, D.aux_sym_7570 U p → D.aux_sym_179 (D.aux_decl_364 p) p ⊆ D.aux_sym_179 U p := fun U a v h => ⟨h.1, aux_sym_7129 (V := D.aux_decl_364 p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.aux_sym_7570 U y → p ∈ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) → ∃ γ ∈ D.aux_sym_5807 M, D.aux_sym_7570 (U.map (aux_sym_5088 γ).mulVecLin) p ∧
      aux_sym_47 γ '' D.aux_sym_179 U y = D.aux_sym_179 (U.map (aux_sym_5088 γ).mulVecLin) p ∧ D.aux_sym_5355 (U.map (aux_sym_5088 γ).mulVecLin) p = D.aux_sym_5355 U y := by
    rintro U y a ⟨γ, hγ, v, aux_sym_6589, rfl⟩
    obtain ⟨o, e⟩ := (aux_sym_5791 D U y (aux_lem_4423 a)).1 v aux_sym_6589
    obtain ⟨c, d, f⟩ := aux_sym_79 lv aux_sym_6849 (((lv D M).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, aux_mem_lem_127 (by simpa using add_mem aux_sym_6589.2 a.2.2)⟩, by rw [← d, aux_eq_lem_15017 aux_sym_6589.2], f.trans e⟩
  have aux_sym_3558 := fun U y (a : D.aux_sym_7570 U y) => (alg D M κ θ 𝒯 m0 aux_sym_9946 b U y (aux_lem_4423 a)).2
  have aux_sym_5495 : p ∈ auxDef_12380 D M p := subset_of_subgroup_lem_4 _ _ (aux_mem_lem_1481 hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, aux_sym_5495⟩, fun S h => ?_⟩, aux_sym_3558 _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, aux_sym_6589, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c aux_sym_6589)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (aux_sym_10662 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ aux_sym_5495)
    exact ⟨_, c, f.trans ((aux_sym_3558 U y a).symm.trans ((congrArg _ e.symm).trans (aux_sym_3558 _ _ am))),
      aux_lem_17073 (((lv D M).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (aux_sym_1032 (D.aux_sym_5807 M)) (((aux_sym_5791 D _ p (aux_lem_4423 am)).2.1 U (aux_lem_4423 a) (le U a)).2 e.le)⟩
end aux_sym_6671.aux_sym_122.M
namespace aux_sym_6671.aux_sym_8411.M
open Matrix Complex aux_sym_6671.AuxStruct54 Metric Filter
open MvPolynomial (eval)
open aux_sym_9078 (mvpolyComplexDistDef_12 aux_sym_6188 aux_sym_5591)
variable {D : AuxStruct54} {M : ℕ} {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {y : ℂ → aux_sym_3583 D.n ℝ} [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (aux_sym_3583 D.n ℝ)}
theorem aux_sym_3724 (B : D.Base M θ 𝒯) (hy : D.AuxNs4853 y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.aux_sym_5811 i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem aux_sym_50 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (B : D.Base M θ 𝒯) (hy : D.AuxNs4853 y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.AuxNs4853 fun t => y (r * t) := by
  have aux_sym_3389 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 aux_sym_3389))
  obtain ⟨r, aux_sym_6612, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := aux_sym_3724 B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds aux_sym_3389)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 aux_sym_6612.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg aux_sym_6612.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have aux_sym_6833 := aux_sym_6833 ch aux_sym_1524 hy aux_sym_6612 r1
  rw [← im, Set.image_image] at aux_sym_6833
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      aux_sym_6833 ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem aux_decl_443 (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (B : D.Base M θ 𝒯) (hy : D.AuxNs4853 y) : ∃ W, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := aux_sym_3724 B hy
  have aux_sym_4298 : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have aux_sym_4170 := (aux_sym_5555 _ _ _ _ _ B.model).1 _ aux_sym_4298 ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, aux_sym_4170, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem of_complex_dist_lem_4 (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (B : D.Base M θ 𝒯) (aux_sym_4170 : aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    mvpolyComplexDistDef_12 (aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W) fun t => aux_sym_9078.F.aux_sym_138 θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have aux_sym_3558 := (aux_sym_6806 _ _ _ _ _ B.model).2 W c₀ aux_sym_4170 h0
  have pr := (((aux_sym_5555 _ _ _ _ _ B.model).2 c₀).1 W aux_sym_4170 h0).1
  generalize aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W = d at j aux_sym_3558
  by_contra e
  have : d + 1 ≤ aux_sym_9078.F.aux_sym_4114 (aux_sym_9078.F.aux_sym_3151 θ c₀ W) := by
    refine ((aux_sym_5336 _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem aux_lt_lem_15 (M0 : 0 < M) (aux_sym_7414 : 3 ∣ M) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (al : auxDef_9491) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (n1 : aux_sym_9078.F.aux_sym_10678) (B : D.Base M θ 𝒯) (hy : D.AuxNs4853 y)
    (aux_sym_4170 : aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W) (aux_sym_10278 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W := by
  have aux_sym_3389 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 aux_sym_3389
  obtain ⟨no, -⟩ := aux_sym_6806 _ _ _ _ _ B.model
  have nb : D.aux_sym_5787 ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [aux_lem_2528 (aux_sym_7515 e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D M κ θ 𝒯 M0 aux_sym_7414 B ⊥ (y 0) nb
  have aux_sym_9003 : ∀ x ∈ aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 ⊥ (y 0)), ∃ γ ∈ D.aux_sym_5807 M, x = aux_sym_47 γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (aux_sym_47 γ) (sub_eq_zero.1 (aux_lem_2528 b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W aux_sym_4170
    ⟨fun x a => aux_lem_14402 aux_sym_4170.1 (aux_sym_10278 0 aux_sym_3389) (aux_subset_lem_201 o.1 a) ((B.sep _ x0 _ (aux_subset_lem_201 o.1 a)).2 (aux_sym_9003 x a)),
      fun a => aux_sym_6833 ch aux_sym_1524 hy one_pos le_rfl ?_⟩)
  have : Countable (aux_sym_5046 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : aux_sym_5046 D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := aux_sym_9003 _ (a (aux_sym_10278 t ht))
  exact ⟨γ.1, c.symm⟩

theorem aux_lem_6635 (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_9088 : aux_sym_6671.F.AuxNs5361) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (al : auxDef_9491) (as : aux_sym_5475) (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452)
    (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (n1 : aux_sym_9078.F.aux_sym_10678) (t0 : auxDef_6795) (t1 : aux_sym_6671.F.AuxNs475) : complexDistDef_9 := by
  rintro D M κ _ θ 𝒯 M0 aux_sym_7414 B V U N v y w hV hy hw rk aux_sym_6643 aux_sym_6589 hU hm h
  replace t0 := t0 D M κ θ 𝒯 M0 aux_sym_7414 B
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, aux_sym_6643, h⟩ : ∃ (c₀ : κ) (y' : ℂ → aux_sym_3583 D.n ℝ) (w' : ℂ → aux_sym_5046 D.n ℂ), y 0 = y' 0 ∧
      D.AuxNs4853 y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ aux_sym_9078.aux_sym_8435 (aux_sym_6188 w') ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.AuxNs5301 (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := aux_sym_50 ch aux_sym_1524 B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans aux_sym_6643, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, aux_sym_8753, aux_sym_10939⟩ := as D M κ θ 𝒯 M0 aux_sym_7414 B _ c₀ a1 c1
  have aux_sym_1252 := t1 D U U' N v y' w' a1 hw rk aux_sym_6643 aux_sym_6589 hU u1 fun t ht => ⟨aux_sym_8753 t ht, (h t ht).2⟩
  obtain ⟨W, aux_sym_4170, aux_sym_10278, aux_sym_6529⟩ := aux_decl_443 aux_sym_5555 B a1
  have aux_sym_8663 := aux_sym_10939 _ _ aux_sym_1252 (of_complex_dist_lem_4 aux_sym_5336 aux_sym_5555 aux_sym_6806 B aux_sym_4170 fun t ht => ⟨aux_sym_10278 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (aux_sym_9088 D U' _).2 u1
  rw [aux_eq_lem_11883 aux_sym_10256 hU hm] at s2
  obtain ⟨aux_sym_7098, aux_sym_9858⟩ := al D M κ θ 𝒯 M0 aux_sym_7414 B _ _ (aux_lem_13982 s1)
  obtain ⟨no, -⟩ := aux_sym_6806 _ _ _ _ _ B.model
  refine ⟨W, aux_sym_4170, aux_sym_10278 0 (mem_ball_self one_pos), aux_sym_6529 V hV fun t ht => (h t ht).1, aux_lt_lem_15 M0 aux_sym_7414 ch aux_sym_1524 al aux_sym_6806 n1 B a1 aux_sym_4170 aux_sym_10278,
    fun x hx => ?_⟩
  have aux_sym_4648 := aux_sym_6529 _ aux_sym_7098.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(aux_sym_8753 t ht).1, aux_sym_7129 le_sup_left (aux_sym_8753 t ht).2⟩, (aux_sym_324 _).symm⟩) hx
  have h_step_39768 := (t0.2 x (aux_subset_lem_201 aux_sym_4170.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, aux_sym_4648⟩
  have aux_sym_2875 := (n1 _ _ _ no).2.2.2.1 _ _ h_step_39768
  have aux_sym_4409 := (t0.2 _ hU.1).2.1
  rw [aux_sym_9858] at aux_sym_2875
  rw [aux_sym_4409]
  omega

end aux_sym_6671.aux_sym_8411.M
theorem aux_sym_4729.F.aux_sym_35 {σ : ℂ ≃+* ℂ} {ζ x : ℂ} (h : σ ζ = ζ) (m : x ∈ IntermediateField.adjoin ℚ {ζ}) : σ x = x :=
  (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField σ.toRingHom (.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
    (Set.singleton_subset_iff.2 h) m
namespace aux_sym_6671.aux_sym_2902.aux_sym_6501
open Matrix Module aux_sym_6671.L aux_sym_6671.AuxStruct54
open aux_sym_9078 (aux_sym_5591)
theorem aux_lem_7996 (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_3657 : aux_sym_9078.F.aux_sym_5953) (lv : aux_sym_6671.F.aux_sym_3085) (aux_sym_9088 : aux_sym_6671.F.AuxNs5361) (aux_sym_6849 : aux_sym_6671.F.aux_sym_11004) (aux_sym_1033 : aux_sym_6671.F.auxDef_6035) (fd : aux_sym_6671.F.auxDef_4529)
    (t0 : auxDef_6795) (ho : AuxStruct23.complexContinuousNormDef_2) (re : auxDef_13711) (al : auxDef_9491) (aux_sym_4629 : finrankDef_51) : schemeIntermediateFieldDef := by
  intro S D M M0 aux_sym_7414 ζ hz
  replace aux_sym_4629 := aux_sym_4629 S D
  generalize S.C D = C at aux_sym_4629 hz ⊢
  obtain ⟨B, hζ⟩ := C.base M M0 aux_sym_7414
  replace t0 := t0 D M _ _ _ M0 aux_sym_7414 B
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_step_29963 : ∀ U y, aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact aux_sym_122.aux_sym_7798 (((lv D M).1 γ).1 a).1 b.1
  have aux_sym_7594 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ p ∈ D.X, ∃ p', aux_sym_9078.F.AuxNs39 D.X (C.θ M) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex M σ M0 aux_sym_7414 h).1 p hp
      exact ⟨p', (C.ex M σ M0 aux_sym_7414 h).2 p p' u m c, (aux_sym_4629 σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, aux_lem_29828⟩, Set.Subset.antisymm
    (fun x h => aux_sym_122.subset_of_subgroup_lem_4 _ _ ⟨h, aux_lem_29828⟩) (h_step_29963 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (aux_sym_7594 σ (aux_sym_35 h hz) p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D M _ _ _ M0 aux_sym_7414 B U y (aux_lem_4423 a)).1, (aux_sym_3657 _ _ D.X (C.θ M)).2 aux_sym_9078.F.aux_sym_4014 _ {x ∈ D.aux_sym_179 U y | D.aux_sym_3590 x}
      (fun x h => aux_sym_122.subset_of_subgroup_lem_4 _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => aux_sym_1647 ((aux_sym_1524 _ aux_lem_22399).2.1 _
        (((aux_sym_1033 D).1.image fun z => C.θ M z j / C.θ M z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := aux_sym_7594 σ (s _ (iff_of_complex_lem_70.2 hζ)) x h.1.1
      exact ⟨x', ((aux_sym_1033 D).2.1 x' c.2.1).2 (e.trans (((aux_sym_1033 D).2.1 x h.1.1).1 h.2)),
        (aux_lem_26092 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.aux_sym_179 U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.aux_sym_5811 i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.aux_sym_179 U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => aux_sym_122.aux_eq_lem_15017 h.2 ▸ (aux_sym_1033 D).2.2 U x (((aux_sym_9088 D U y).1 a).1 x h)
      intro p hp
      have hX := h_step_29963 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (aux_sym_8411.aux_lem_14402 (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D M M0
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => aux_sym_1032 (D.aux_sym_5807 M) (D.aux_sym_179 U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D M).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := aux_sym_122.aux_sym_79 lv aux_sym_6849 u (aux_lem_4423 a)
    refine ⟨_, Set.mem_biUnion hP ⟨aux_sym_122.aux_lem_17073 u d, _, r, n⟩, ?_⟩
    rw [aux_sym_122.aux_eq_lem_15017 (x := aux_sym_47 γ y) (y := 0) (by rw [sub_zero]; exact aux_sym_122.aux_mem_lem_127 a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (aux_sym_122.aux_sym_10662 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← aux_sym_122.aux_sym_10662, inv_mul_cancel_right]⟩
end aux_sym_6671.aux_sym_2902.aux_sym_6501
