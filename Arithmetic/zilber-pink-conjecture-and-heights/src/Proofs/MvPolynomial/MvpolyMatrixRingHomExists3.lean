import Proofs.MvPolynomial.MvpolyMatrixSubgroupEq

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2664
open Matrix Complex Set MvPolynomial aux_sym_6671.AuxStruct23
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_4418)
open AuxNs383.aux_sym_5238 (aux_sym_9434)
variable {D E : AuxStruct54} {κ : Type} [Fintype κ] {M j : ℕ} {θ : aux_sym_3583 D.n ℝ → κ → ℂ}

theorem aux_exists_lem_339 (lo : AuxStruct23.aux_sym_672) {𝒯} (B : D.Base M θ 𝒯) (m0 : 0 < M) (aux_sym_9946 : 3 ∣ M) : ∃ k, MvpolySubgroupComplexStruct4 D M (D.aux_sym_5807 M) k θ := by
  obtain ⟨k, aux_sym_5270, aux_sym_4002⟩ := B.full
  refine ⟨k * 1, ⟨by omega, m0, aux_sym_9946, ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩, fun i =>
    (aux_sym_4002 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩⟩,
    fun y u y' v h => ((B.sep y u y' v).1 h).imp fun γ a => ⟨a.1, y, rfl, a.2⟩, B.aux_sym_8220, fun x u => ?_⟩
  obtain ⟨T, t, t0⟩ := B.model.aux_sym_4076 x u
  obtain ⟨c, c0, -⟩ := aux_sym_4537 (B.model.ne x u)
  have ev : ∀ z : κ → ℂ, eval z (X c * ∏ i ∈ T, X i) = z c * ∏ i ∈ T, z i := fun z => by simp
  refine ⟨1 + T.card, X c * ∏ i ∈ T, X i, by omega, (isHomogeneous_X ℂ c).mul (by
    simpa using IsHomogeneous.prod T X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i), (ev _).trans_ne (mul_ne_zero c0 t0),
    fun ε ε0 => (lo D M κ θ 𝒯 m0 aux_sym_9946 B ε ε0).imp fun K a => ⟨a.1, a.2.1, fun y v w n =>
      a.2.2 T t y v (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n))⟩⟩
  rw [ev, norm_mul, pow_add, pow_one, mul_left_comm] at w
  rw [mul_left_comm, mul_left_comm ε]
  exact w.trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ c) (norm_nonneg _))
theorem aux_sym_3150 (lv : F.aux_sym_3085) (m0 : aux_sym_67) {P : AuxNs3698 E} (h : ∀ M σ z z' w, 0 < M → 3 ∣ M → P.AuxNs1714 σ z z' w →
    ∃ R : aux_sym_3583 E.n ℝ → aux_sym_3583 E.n ℝ → Prop, (∀ x' ∈ E.X, ∃ x, R x x' ∧ P.aux_sym_2561 σ w M x x') ∧
    ∀ W, aux_sym_995 E M W → ∀ x ∈ E.X, x ∉ W → ∃ f : aux_sym_3583 E.n ℝ → ℂ, ∃ f' ∈ E.aux_sym_4913, f x ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧
      ∀ a a', R a a' → (f a = 0 ↔ f' a' = 0)) : AuxNs1361 P := fun M σ z z' w m1 aux_sym_9946 mk W cl => by
  obtain ⟨R, aux_sym_625, h⟩ := h M σ z z' w m1 aux_sym_9946 mk
  obtain ⟨-, -, -, a⟩ := m0 E P σ z z' w mk
  have key : ∀ x x', P.aux_sym_2561 σ w M x x' → x' ∈ aux_sym_1032 (E.aux_sym_5807 M) (aux_sym_4418 (P.aux_sym_2561 σ w M) W) → x ∈ W :=
    fun x x' b ⟨γ, g, y', ⟨y, aux_sym_2778, y2⟩, e⟩ => by
      obtain ⟨δ, d, _, rfl, rfl⟩ := ((a M y y' m1 aux_sym_9946 y2).2 x x' b).2 ⟨γ, g, y', rfl, e⟩
      exact of_subgroup_lem_10.1 cl.2 δ d _ aux_sym_2778
  have sub : aux_sym_4418 (P.aux_sym_2561 σ w M) W ⊆ E.X := fun x' ⟨_, _, _, b, _⟩ => (P.wf _ _ _ _ b).2.1
  refine ⟨aux_sym_9434.2 ⟨sub, fun x' u n => ?_⟩, of_subgroup_lem_10.2 fun γ g x' u => ?_⟩
  · obtain ⟨x, b, b'⟩ := aux_sym_625 x' u
    obtain ⟨f, f', f1, f2, aux_sym_2616, aux_sym_9157⟩ := h W cl x (b'.elim fun _ c => (P.wf _ _ _ _ c.1).1) fun v => n ⟨x, v, b'⟩
    exact ⟨f', f1, fun v => f2 ((aux_sym_9157 x x' b).2 v), fun y' v => (aux_sym_625 y' (sub v)).elim fun y c =>
      (aux_sym_9157 y y' c.1).1 (aux_sym_2616 y (key y y' c.2 (subset_of_subgroup_lem_4 _ _ v)))⟩
  · obtain ⟨x, -, b⟩ := aux_sym_625 _ (aux_sym_9938 lv g (sub u))
    exact ⟨x, key _ _ b ⟨γ, g, x', u, rfl⟩, b⟩
theorem aux_sym_4629 {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) (σ : ℂ ≃+* ℂ) {x y : κ → ℂ} (h : aux_sym_5591 (fun i => σ (x i)) y) :
    eval x Q = 0 ↔ eval y (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  have := map_eval (σ : ℂ →+* ℂ) x Q
  rw [aux_eq_lem_10476 (q.map _), mul_eq_zero_iff_left (pow_ne_zero j s0)]
  exact ⟨fun z => this.symm.trans (by rw [z, map_zero]), fun z => σ.injective ((this.trans z).trans (map_zero σ).symm)⟩
theorem prod_mem_of_matrix_complex_lem_3 (h : ∀ i, (fun y => θ y i) ∈ D.aux_sym_4913) (A : Matrix κ κ ℂ) (I : Fin j → κ) :
    (fun y => ∏ l, (A *ᵥ θ y) (I l)) ∈ D.aux_sym_4913 :=
  prod_lem_85 (R := aux_sym_5355 D) fun _ _ => aux_sym_5526 fun i _ => mul_mem (mem_of_complex_lem_118 _) (h i)

theorem aux_sym_6886 (lv : F.aux_sym_3085) (lo : AuxStruct23.aux_sym_672) (pd : AuxNs217) (lp : aux_sym_7822) (pm : aux_sym_5904) (m0 : aux_sym_67) (wz : complexDef_113) (wp : complexProdDef_12) (aux_sym_2220 : matrixSubgroupComplexDef_2) : aux_sym_4958 :=
    fun g D' ρ π s T t D C => by
  obtain ⟨E, e, p⟩ := pd D D'
  obtain ⟨P, hP⟩ := pm D D' E e p (auxDef_13783 C) T
  refine ⟨E, e, P, p, hP, aux_sym_3150 lv m0 fun M σ z z' w m1 aux_sym_9946 mk => ?_⟩
  obtain ⟨Λ, k', κ', _, θ', B', a'⟩ := aux_sym_2220 g D' ρ π s T t M m1 aux_sym_9946
  have b := (C.base M m1 aux_sym_9946).1
  obtain ⟨k, B⟩ := aux_exists_lem_339 lo b m1 aux_sym_9946
  obtain ⟨G, B''⟩ := wp D D' E e p M _ Λ k k' _ _ _ _ B B'
  obtain ⟨x₀, y₀, u, x₁, y₁, u', c, c', -, -, cg⟩ := (hP σ z z' w).1 mk
  obtain ⟨A, -, a⟩ := C.lin M σ x₀ y₀ u m1 aux_sym_9946 c
  obtain ⟨A', a'⟩ := a' σ x₁ y₁ u' c'
  obtain ⟨p1, p2⟩ := aux_decl_188 lp p
  refine ⟨fun x x' => aux_sym_5591 (fun i => σ (aux_sym_2838 e (fun x (I : Fin k' → _) => ∏ l, C.θ M x (I l))
    (fun x (I : Fin k → _) => ∏ l, θ' x (I l)) x i)) (aux_sym_2838 e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    (fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) x'), fun z hz => ?_, fun W cl x hx n => ?_⟩
  · obtain ⟨y, y', rfl⟩ := aux_eq_lem_12131 e z
    obtain ⟨h1, h2⟩ := (p.2.1 y y').1 hz
    obtain ⟨u₀, -, mk', aux_sym_1850⟩ := (m0 D (auxDef_13783 C) σ x₀ y₀ u c).1
    obtain ⟨x, m⟩ := (auxDef_13783 C).tot M _ _ _ _ m1 aux_sym_9946 mk' y h1
    obtain ⟨v, d, aux_sym_3836⟩ := (aux_sym_1850 M m1 x y).2 m
    obtain ⟨x', ⟨v', d', h_step_34110⟩, s', h_step_51066, h'⟩ := a' y' h2
    obtain ⟨s, s0, h⟩ := (a x (C.wf _ _ _ _ d).1).2 y v d aux_sym_3836
    refine ⟨aux_sym_297 e x x', ⟨s ^ k' * s' ^ k, mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ h_step_51066), _root_.funext fun I => ?_⟩,
      fun N => aux_sym_3452 e (v N) (v' N), (hP _ _ _ _).2 ⟨x, y, v, x', y', v', d, d', rfl, rfl, fun _ _ _ _ => by simp⟩, fun i j => ?_⟩
    · simp only [aux_eq_lem_13905, h, h', Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_mul, map_prod]
      ring
    have aux_sym_3044 : (M : ℤ) ∣ (aux_sym_3452 e (v M) (v' M) - aux_sym_3452 e (u M) (u' M)) i j := by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
      exacts [by simpa [aux_sym_3452] using aux_sym_3836 i j, by simp [aux_sym_3452], by simp [aux_sym_3452], by simpa [aux_sym_3452] using h_step_34110 i j]
    have := aux_sym_3044.sub (cg M m1 i j)
    simp only [Matrix.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨_, ⟨j, Q, q, -, rfl⟩, f2, aux_sym_2616⟩ := (aux_sym_9434.1 (wz E M G _ _ _ B'' W cl)).2 x hx n
  exact ⟨_, _, mvpoly_eval_mem_of_complex_lem_3 (θ := aux_sym_2838 e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) (fun I => mul_mem (p1.aux_sym_5355 (prod_mem_of_matrix_complex_lem_3 b.aux_sym_5811 A I.1))
      (p2.aux_sym_5355 (prod_mem_of_matrix_complex_lem_3 (fun i => (B'.aux_sym_4243.2.2.2.2 i).1) A' I.2))) (MvPolynomial.map (σ : ℂ →+* ℂ) Q), f2, aux_sym_2616,
    fun _ _ => aux_sym_4629 q σ⟩

end aux_sym_6671.aux_sym_2902.AuxNs2664
