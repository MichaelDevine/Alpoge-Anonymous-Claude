import Proofs.MvPolynomial.MvpolyMatrixFinrankEqZero3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_8411
open Matrix Complex aux_sym_6671.AuxStruct54 Metric Filter
open MvPolynomial (eval)
open aux_sym_9078 (mvpolyComplexDistDef_12 aux_sym_6188 aux_sym_5591)

variable {D : AuxStruct54} {κ : Type} {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {y : ℂ → aux_sym_3583 D.n ℝ}

theorem aux_sym_6833 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (h : D.AuxNs4853 y) {r : ℝ} (aux_sym_6612 : 0 < r) (r1 : r ≤ 1) : ¬ (y '' ball 0 r).Countable := by
  intro c
  obtain ⟨h1, h2, t, ht, h3⟩ := h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.co D.y₀ (y t) = D.co D.y₀ (y 0) := funext fun i =>
    ((h1 i).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball 0 1).isPreconnected (mem_ball_self one_pos) (mem_of_superset (ball_mem_nhds 0 aux_sym_6612) fun s hs =>
        (c.image fun x => D.co D.y₀ x i).isTotallyDisconnected _ (Set.image_image _ _ _).ge
          ((convex_ball 0 r).isPreconnected.image _ ((h1 i).continuousOn.mono (ball_subset_ball r1))) ⟨s, hs, rfl⟩
            ⟨0, mem_ball_self aux_sym_6612, rfl⟩) ht
  obtain ⟨-, a, b⟩ := aux_sym_7565 ch aux_sym_1524 x0 (h2 0 (mem_ball_self one_pos))
  exact h3 ((((aux_sym_1524 D).2.2 _ x0).2.2.2 _ _ a b).1 _ (e ▸ (aux_sym_7565 ch aux_sym_1524 x0 (h2 t ht)).2.2))

theorem aux_lem_14402 {V : Set (aux_sym_3583 D.n ℝ)} (h : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) V) {p q : aux_sym_3583 D.n ℝ} (hp : p ∈ V) (hq : q ∈ D.X)
    (e : aux_sym_5591 (θ p) (θ q)) : q ∈ V := by
  obtain ⟨T, t, rfl⟩ := h
  obtain ⟨s, -, e⟩ := e
  refine ⟨hq, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := t hf
  have : eval (s • θ p) P = s ^ k * eval (θ p) P := by
    rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [a.degree_eq_sum_deg_support hm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]
    ring
  exact (congrArg (eval · P) e).trans (this.trans (mul_eq_zero_of_right _ (hp.2 _ hf)))

theorem aux_lem_7253 {a b : κ → ℂ} (h : aux_sym_5591 a b) : aux_sym_5591 b a :=
  h.elim fun s u => ⟨s⁻¹, inv_ne_zero u.1, by rw [u.2, inv_smul_smul₀ u.1]⟩
theorem aux_sym_324 {n : ℕ} (x : aux_sym_3583 n ℝ) : aux_sym_47 1 x = x := by simp [aux_sym_47]
theorem aux_subset_lem_201 {V : Set (aux_sym_3583 D.n ℝ)} (h : aux_sym_9078.F.aux_sym_223 D.X (aux_sym_9078.F.aux_sym_4243 θ) V) : V ⊆ D.X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ u => u.1

section
variable [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (aux_sym_3583 D.n ℝ)}

theorem aux_sym_3724 (B : D.Base 3 θ 𝒯) (hy : D.AuxNs4853 y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.aux_sym_5811 i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem aux_sym_50 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (B : D.Base 3 θ 𝒯) (hy : D.AuxNs4853 y) : ∃ (c₀ : κ) (r : ℂ),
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

theorem aux_decl_443 (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (B : D.Base 3 θ 𝒯) (hy : D.AuxNs4853 y) : ∃ W, aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W ∧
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

theorem of_complex_dist_lem_4 (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (B : D.Base 3 θ 𝒯) (aux_sym_4170 : aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W)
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

theorem aux_lem_2528 {n : ℕ} {x : aux_sym_3583 n ℝ} (a : x ∈ aux_sym_4713 (⊥ : aux_sym_5898 n)) : x = 0 :=
  (Submodule.span_le (p := ⊥)).2 (Set.forall_mem_image.2 (by
    rintro _ rfl; exact funext fun _ => Rat.cast_zero)) a

theorem aux_lt_lem_15 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (al : auxDef_9491) (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (n1 : aux_sym_9078.F.aux_sym_10678) (B : D.Base 3 θ 𝒯) (hy : D.AuxNs4853 y)
    (aux_sym_4170 : aux_sym_9078.F.auxDef_14139 D.X (aux_sym_9078.F.aux_sym_4243 θ) W) (aux_sym_10278 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < aux_sym_9078.F.dim D.X (aux_sym_9078.F.aux_sym_4243 θ) W := by
  have aux_sym_3389 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 aux_sym_3389
  obtain ⟨no, -⟩ := aux_sym_6806 _ _ _ _ _ B.model
  have nb : D.aux_sym_5787 ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [aux_lem_2528 (aux_sym_7515 e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D 3 κ θ 𝒯 three_pos dvd_rfl B ⊥ (y 0) nb
  have aux_sym_9003 : ∀ x ∈ aux_sym_1032 (D.aux_sym_5807 3) (D.aux_sym_179 ⊥ (y 0)), ∃ γ ∈ D.aux_sym_5807 3, x = aux_sym_47 γ (y 0) := by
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
end

theorem aux_eq_lem_11883 (aux_sym_10256 : F.aux_sym_3740) {U : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ} (hU : D.aux_sym_7570 U x) (hm : D.aux_sym_5355 U x = D.sd x) :
    D.slice (D.aux_decl_364 x) x = D.slice U x := by
  have a := aux_sym_10256 D _ _ (aux_lem_13982 hU)
  have b := (aux_sym_10256 D _ _ (aux_lem_13982 a.2.2.2.2.1)).2.2.2.2.2.2.1
  have c : D.aux_decl_364 x ≤ U := sInf_le (s := {U | D.Sub U ∧ x ∈ aux_sym_4713 U}) hU.2
  have d : D.slice (D.aux_decl_364 x) x ≤ D.slice U x := inf_le_inf_right _ (Submodule.span_mono (Set.image_mono c))
  exact Submodule.eq_of_le_of_finrank_eq d (b.trans (hm.symm.trans a.2.2.2.2.2.2.1.symm))

theorem aux_decl_177 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_9088 : F.AuxNs5361) (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (al : auxDef_9491) (as : aux_sym_5475) (aux_sym_5336 : aux_sym_9078.F.AuxNs249) (aux_sym_5555 : aux_sym_9078.F.AuxNs452)
    (aux_sym_6806 : aux_sym_9078.F.aux_sym_8323) (n1 : aux_sym_9078.F.aux_sym_10678) (t0 : F.auxDef_4846) (t1 : F.AuxNs475) : F.aux_sym_1183 := by
  rintro D _ κ _ θ 𝒯 M0 aux_sym_7414 B rfl V U N v y w hV hy hw rk aux_sym_6643 aux_sym_6589 hU hm h
  replace t0 := t0 D 3 κ θ 𝒯 M0 aux_sym_7414 B rfl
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
  obtain ⟨U', u1, aux_sym_8753, aux_sym_10939⟩ := as D 3 κ θ 𝒯 M0 aux_sym_7414 B _ c₀ a1 c1
  have aux_sym_1252 := t1 D U U' N v y' w' a1 hw rk aux_sym_6643 aux_sym_6589 hU u1 fun t ht => ⟨aux_sym_8753 t ht, (h t ht).2⟩
  obtain ⟨W, aux_sym_4170, aux_sym_10278, aux_sym_6529⟩ := aux_decl_443 aux_sym_5555 B a1
  have aux_sym_8663 := aux_sym_10939 _ _ aux_sym_1252 (of_complex_dist_lem_4 aux_sym_5336 aux_sym_5555 aux_sym_6806 B aux_sym_4170 fun t ht => ⟨aux_sym_10278 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (aux_sym_9088 D U' _).2 u1
  rw [aux_eq_lem_11883 aux_sym_10256 hU hm] at s2
  obtain ⟨aux_sym_7098, aux_sym_9858⟩ := al D 3 κ θ 𝒯 M0 aux_sym_7414 B _ _ (aux_lem_13982 s1)
  obtain ⟨no, -⟩ := aux_sym_6806 _ _ _ _ _ B.model
  refine ⟨W, aux_sym_4170, aux_sym_10278 0 (mem_ball_self one_pos), aux_sym_6529 V hV fun t ht => (h t ht).1, aux_lt_lem_15 ch aux_sym_1524 al aux_sym_6806 n1 B a1 aux_sym_4170 aux_sym_10278,
    fun x hx => ?_⟩
  have aux_sym_4648 := aux_sym_6529 _ aux_sym_7098.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(aux_sym_8753 t ht).1, aux_sym_7129 le_sup_left (aux_sym_8753 t ht).2⟩, (aux_sym_324 _).symm⟩) hx
  have h_step_39768 := (t0.2 x (aux_subset_lem_201 aux_sym_4170.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, aux_sym_4648⟩
  have aux_sym_2875 := (n1 _ _ _ no).2.2.2.1 _ _ h_step_39768
  have aux_sym_4409 := (t0.2 _ hU.1).2.1
  rw [aux_sym_9858] at aux_sym_2875
  rw [aux_sym_4409]
  omega

theorem aux_lem_11945 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_9088 : F.AuxNs5361) (al : auxDef_9491) (re : auxDef_12687) (aux_sym_2891 : auxDef_2420) (aux_sym_2767 : auxDef_1901) (co : auxDef_12337)
    (t0 : F.auxDef_4846) (t2 : F.aux_sym_1183) : auxDef_13518 := by
  intro D κ _ θ 𝒯 B V hV ε e0
  classical
  replace t0 := t0 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl
  have sp : ∀ p ∈ D.X, ∀ q ∈ D.X, aux_sym_5591 (θ p) (θ q) → D.aux_sym_3023 q ⊆ D.aux_sym_3023 p := fun p a q b e => by
    obtain ⟨u, w⟩ := (t0.2 p a).1.1
    obtain ⟨U, x, c, d⟩ := (t0.1 _).1 u
    exact (t0.2 q b).1.2 ⟨u, aux_lem_14402 (d ▸ (al D 3 κ θ 𝒯 three_pos dvd_rfl B U x (aux_lem_13982 c)).1.1) w b e⟩
  obtain ⟨c, PP, c0, re⟩ := re D
  choose 𝒞 s1 s2 using fun P => aux_sym_2891 D P c c0
  choose L aux_sym_2767 using fun P => aux_sym_2767 D P c c0
  choose C co using fun a => co D 3 κ θ 𝒯 three_pos dvd_rfl B a V (ε / 2) hV (half_pos e0)
  obtain ⟨K, K1, K2⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ P ∈ PP, L P ≤ K := (PP.finite_toSet.image L).bddAbove.elim fun K h =>
    ⟨max 1 K, le_max_left _ _, fun P u => le_max_of_le_right (h ⟨P, u, rfl⟩)⟩
  obtain ⟨A, hA⟩ : ∃ A : Finset D.AuxNs3719, ∀ P ∈ PP, ∀ a ∈ 𝒞 P, a ∈ A := ⟨PP.biUnion fun P => (s1 P).toFinset,
    fun P u a w => Finset.mem_biUnion.2 ⟨P, u, (s1 P).mem_toFinset.2 w⟩⟩
  refine ⟨(∑ a ∈ A, C a) * K ^ (ε / 2), fun r T S T1 hS hp hc => ?_⟩
  have aux_sym_1183 : (1 : ℝ) ≤ T := Nat.one_le_cast.2 T1
  choose! q aux_sym_1323 aux_sym_1492 aux_sym_4257 using fun p (u : p ∈ S) => show ∃ q, aux_sym_5591 (θ p) (θ q) ∧ D.aux_sym_3023 q = D.aux_sym_3023 p ∧
      ∃ P ∈ PP, D.aux_sym_22 P c q by
    have a := aux_subset_lem_201 hV (hS p u).1
    obtain ⟨γ, b, P, d, e⟩ := re p a
    have f := (B.sep _ a _ e.1).2 ⟨γ, b, rfl⟩
    exact ⟨_, f, (sp _ a _ e.1 f).antisymm (sp _ e.1 _ a (aux_lem_7253 f)), P, d, e⟩
  choose! v aux_sym_6589 using fun x (u : x ∈ S.image q) => show ∃ v : aux_sym_5046 D.n ℤ, (x ∈ V ∧ D.sd x = r ∧ ∃ a ∈ A, x ∈ a.set) ∧
      (∀ i j, |(v i j : ℝ)| ≤ K * T ^ 2) ∧ ∃ U N, D.aux_sym_7570 U x ∧ D.aux_sym_5355 U x = D.sd x ∧ D.AuxNs244 U N v by
    obtain ⟨p, u', rfl⟩ := Finset.mem_image.1 u
    replace u := u'
    obtain ⟨a1, a2, N, a3, aux_sym_6438⟩ := hS p u
    obtain ⟨P, aux_sym_8407, aux_sym_6691⟩ := aux_sym_4257 p u
    rw [← aux_sym_1492 p u] at a2 aux_sym_6438
    obtain ⟨U, c1, c2, aux_sym_10146⟩ := ((t0.2 _ aux_sym_6691.1).2.2 N).1 aux_sym_6438
    obtain ⟨v, d1, d2⟩ := aux_sym_2767 P U _ N aux_sym_6691 (aux_lem_13982 c1) aux_sym_10146
    exact ⟨v, ⟨aux_lem_14402 hV a1 aux_sym_6691.1 (aux_sym_1323 p u), (t0.2 _ aux_sym_6691.1).2.1.symm.trans a2, (s2 P _ aux_sym_6691).imp fun a w =>
      ⟨hA P aux_sym_8407 a w.1, w.2⟩⟩, fun i j => (d1 i j).trans (by have := K2 P aux_sym_8407; gcongr), U, N, c1, c2, aux_sym_10146.1, d2⟩
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt (s := A) (f := fun a => C a * (K * T ^ 2) ^ (ε / 2))
    (g := fun a => (((S.image q).filter (· ∈ a.set)).card : ℝ)) (by
      rw [← Finset.sum_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← mul_assoc, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      refine hc.trans_le ?_
      rw [← Finset.card_image_of_injOn (f := q) fun p u p' u' e => hp p u p' u' (by
        obtain ⟨s, a, b⟩ := aux_sym_1323 p u
        obtain ⟨s', a', b'⟩ := aux_lem_7253 (aux_sym_1323 p' u')
        exact ⟨s' * s, mul_ne_zero a' a, by rw [b', ← e, b, smul_smul]⟩)]
      exact_mod_cast (Finset.card_le_card fun x u => Finset.mem_biUnion.2 ((aux_sym_6589 x u).1.2.2.imp fun a w =>
        ⟨w.1, Finset.mem_filter.2 ⟨u, w.2⟩⟩)).trans Finset.card_biUnion_le)
  obtain ⟨x, x1, x', aux_sym_9368, y, w, aux_sym_2778, y2, rfl, h_step_28263, aux_sym_9215, h_step_20990⟩ := co a _ _ v (by nlinarith) (fun x u => by
    obtain ⟨a1, a2, U, N, a3, -, aux_sym_6438⟩ := aux_sym_6589 x (Finset.mem_filter.1 u).1
    exact ⟨a1.1, (Finset.mem_filter.1 u).2, ((aux_sym_10256 D U x (aux_lem_13982 a3)).2.2.2.2.2.2.2.2 N _ aux_sym_6438 x a3.1).2 (aux_lem_13982 a3), a2⟩) ha
  replace x1 := (Finset.mem_filter.1 x1).1
  obtain ⟨a1, -, U, N, a3, aux_sym_6438, aux_sym_6135⟩ := aux_sym_6589 x' (Finset.mem_filter.1 aux_sym_9368).1
  have aux_sym_3389 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have aux_sym_8407 := aux_lem_26489 aux_sym_10256 aux_sym_5791 a3 (((aux_sym_10256 D U _ (aux_lem_13982 a3)).2.2.2.2.2.2.2.2 N _ aux_sym_6135 _ (aux_sym_2778.2.1 0 aux_sym_3389)).1 (h_step_28263 ▸ (h_step_20990 0 aux_sym_3389).2))
  obtain ⟨W, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := t2 D 3 κ θ 𝒯 three_pos dvd_rfl B rfl V U N _ y w hV aux_sym_2778 y2 aux_sym_9215 h_step_28263 aux_sym_6135 (((aux_sym_9088 D U _).1 a3).1 _ aux_sym_8407)
    (((aux_sym_5791 D U _ (aux_lem_13982 a3)).1 _ aux_sym_8407).2.trans (aux_sym_6438.trans (a1.2.1.trans (aux_sym_6589 _ x1).1.2.1.symm))) h_step_20990
  obtain ⟨p, u, e⟩ := Finset.mem_image.1 x1
  rw [← e] at aux_sym_4350 aux_sym_725
  exact ⟨p, u, W, aux_sym_7167, aux_lem_14402 aux_sym_7167.1 aux_sym_4350 (aux_subset_lem_201 hV (hS p u).1) (aux_lem_7253 (aux_sym_1323 p u)), aux_sym_1492 p u ▸ aux_sym_725⟩

end aux_sym_6671.aux_sym_8411
