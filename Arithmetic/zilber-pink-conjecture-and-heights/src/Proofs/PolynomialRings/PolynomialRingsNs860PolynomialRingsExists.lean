import Proofs.PolynomialRings.PolynomialRingsNs860SumExistsLin

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs806.PolynomialRingsNs860
open Matrix Complex Set MvPolynomial PureShimura.AbelianHeightsNs16
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (IsAbsExistsPred156)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94)
variable {D E : PolynomialRingsNs280} {κ : Type} [Fintype κ] {M j : ℕ} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ}

theorem polynomial_rings_exists_lem_494 (lo : AbelianHeightsNs16.IsCompactNormExistsPred) {𝒯} (B : D.Base M θ 𝒯) (m0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M) : ∃ k, MvpolyPolyDerivStruct34 D M (D.core_arithmetic_eq_of_matrix_lem_476 M) k θ := by
  obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := B.full
  refine ⟨k * 1, ⟨by omega, m0, abelian_heights_eq_lem_2914, ⟨le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩, fun i =>
    (matrixLinearDef_580 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun _ _ => (eval_X i).symm⟩⟩,
    fun y u y' v h => ((B.sep y u y' v).1 h).imp fun γ a => ⟨a.1, y, rfl, a.2⟩, B.core_arithmetic_eq_lem_19028, fun x u => ?_⟩
  obtain ⟨T, t, t0⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 x u
  obtain ⟨c, c0, -⟩ := IsMatrixLinearLePred76 (B.model.ne x u)
  have ev : ∀ z : κ → ℂ, eval z (X c * ∏ i ∈ T, X i) = z c * ∏ i ∈ T, z i := fun z => by simp
  refine ⟨1 + T.card, X c * ∏ i ∈ T, X i, by omega, (isHomogeneous_X ℂ c).mul (by
    simpa using IsHomogeneous.prod T X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i), (ev _).trans_ne (mul_ne_zero c0 t0),
    fun ε ε0 => (lo D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 B ε ε0).imp fun K a => ⟨a.1, a.2.1, fun y v w n =>
      a.2.2 T t y v (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 n))⟩⟩
  rw [ev, norm_mul, pow_add, pow_one, mul_left_comm] at w
  rw [mul_left_comm, mul_left_comm ε]
  exact w.trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm _ c) (norm_nonneg _))
theorem artin_galois_exists_lem_268 (lv : F.CanonicalHeights) (m0 : MatrixLinearNs14) {P : MatrixLinearNs1490 E} (h : ∀ M σ z z' w, 0 < M → 3 ∣ M → P.SchemesCurvesNs244 σ z z' w →
    ∃ R : IsPolynomialRingsEqPred490 E.n ℝ → IsPolynomialRingsEqPred490 E.n ℝ → Prop, (∀ x' ∈ E.X, ∃ x, R x x' ∧ P.IsMatrixLinearExistsPred124 σ w M x x') ∧
    ∀ W, ConvexMeasureGenNs E M W → ∀ x ∈ E.X, x ∉ W → ∃ f : IsPolynomialRingsEqPred490 E.n ℝ → ℂ, ∃ f' ∈ E.IsNormAbsExistsPred8, f x ≠ 0 ∧ (∀ a ∈ W, f a = 0) ∧
      ∀ a a', R a a' → (f a = 0 ↔ f' a' = 0)) : MatrixLinearNs510 P := fun M σ z z' w m1 abelian_heights_eq_lem_2914 mk W cl => by
  obtain ⟨R, artin_galois_eq_of_matrix_lem, h⟩ := h M σ z z' w m1 abelian_heights_eq_lem_2914 mk
  obtain ⟨-, -, -, a⟩ := m0 E P σ z z' w mk
  have key : ∀ x x', P.IsMatrixLinearExistsPred124 σ w M x x' → x' ∈ abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 M) (IsAbsExistsPred156 (P.IsMatrixLinearExistsPred124 σ w M) W) → x ∈ W :=
    fun x x' b ⟨γ, g, y', ⟨y, core_arithmetic_le_lem_1694, y2⟩, e⟩ => by
      obtain ⟨δ, d, _, rfl, rfl⟩ := ((a M y y' m1 abelian_heights_eq_lem_2914 y2).2 x x' b).2 ⟨γ, g, y', rfl, e⟩
      exact artin_galois_eq_lem_3646.1 cl.2 δ d _ core_arithmetic_le_lem_1694
  have sub : IsAbsExistsPred156 (P.IsMatrixLinearExistsPred124 σ w M) W ⊆ E.X := fun x' ⟨_, _, _, b, _⟩ => (P.wf _ _ _ _ b).2.1
  refine ⟨linear_recurrence_iff_lem_94.2 ⟨sub, fun x' u n => ?_⟩, artin_galois_eq_lem_3646.2 fun γ g x' u => ?_⟩
  · obtain ⟨x, b, b'⟩ := artin_galois_eq_of_matrix_lem x' u
    obtain ⟨f, f', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := h W cl x (b'.elim fun _ c => (P.wf _ _ _ _ c.1).1) fun v => n ⟨x, v, b'⟩
    exact ⟨f', f1, fun v => f2 ((linear_recurrence_eq_lem_836 x x' b).2 v), fun y' v => (artin_galois_eq_of_matrix_lem y' (sub v)).elim fun y c =>
      (linear_recurrence_eq_lem_836 y y' c.1).1 (linear_recurrence_eq_lem_228 y (key y y' c.2 (polynomial_rings_mem_lem_546 _ _ v)))⟩
  · obtain ⟨x, -, b⟩ := artin_galois_eq_of_matrix_lem _ (polynomial_rings_mem_lem_578 lv g (sub u))
    exact ⟨x, key _ _ b ⟨γ, g, x', u, rfl⟩, b⟩
theorem val_lt_lem_128 {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j) (σ : ℂ ≃+* ℂ) {x y : κ → ℂ} (h : ConvexMeasureNs1122 (fun i => σ (x i)) y) :
    eval x Q = 0 ↔ eval y (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  have := map_eval (σ : ℂ →+* ℂ) x Q
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_856 (q.map _), mul_eq_zero_iff_left (pow_ne_zero j s0)]
  exact ⟨fun z => this.symm.trans (by rw [z, map_zero]), fun z => σ.injective ((this.trans z).trans (map_zero σ).symm)⟩
theorem prod_mem_of_matrix_lem_8 (h : ∀ i, (fun y => θ y i) ∈ D.IsNormAbsExistsPred8) (A : Matrix κ κ ℂ) (I : Fin j → κ) :
    (fun y => ∏ l, (A *ᵥ θ y) (I l)) ∈ D.IsNormAbsExistsPred8 :=
  card_prod_ne_zero_lem_2 (R := finrankDef_12 D) fun _ _ => artin_galois_lt_of_sum_lem fun i _ => mul_mem (mvpoly_poly_mem_lem_186 _) (h i)

theorem mvpolyPolyIdealDef_138 (lv : F.CanonicalHeights) (lo : AbelianHeightsNs16.IsCompactNormExistsPred) (pd : ArtinGaloisNs40) (lp : IsMatrixLinearIffPred88) (pm : PolynomialRingsRingNs) (m0 : MatrixLinearNs14) (wz : ArtinGaloisStruct120) (wp : IsProdExistsPred6) (matrix_linear_eq_lem_2540 : IsMatrixExistsPred190) : MatrixLinearNs1270 :=
    fun g D' ρ π s T t D C => by
  obtain ⟨E, e, p⟩ := pd D D'
  obtain ⟨P, hP⟩ := pm D D' E e p (matrixLinearDef_1564 C) T
  refine ⟨E, e, P, p, hP, artin_galois_exists_lem_268 lv m0 fun M σ z z' w m1 abelian_heights_eq_lem_2914 mk => ?_⟩
  obtain ⟨Λ, k', κ', _, θ', B', a'⟩ := matrix_linear_eq_lem_2540 g D' ρ π s T t M m1 abelian_heights_eq_lem_2914
  have b := (C.base M m1 abelian_heights_eq_lem_2914).1
  obtain ⟨k, B⟩ := polynomial_rings_exists_lem_494 lo b m1 abelian_heights_eq_lem_2914
  obtain ⟨G, B''⟩ := wp D D' E e p M _ Λ k k' _ _ _ _ B B'
  obtain ⟨x₀, y₀, u, x₁, y₁, u', c, c', -, -, cg⟩ := (hP σ z z' w).1 mk
  obtain ⟨A, -, a⟩ := C.lin M σ x₀ y₀ u m1 abelian_heights_eq_lem_2914 c
  obtain ⟨A', a'⟩ := a' σ x₁ y₁ u' c'
  obtain ⟨p1, p2⟩ := idealSumDef lp p
  refine ⟨fun x x' => ConvexMeasureNs1122 (fun i => σ (artin_galois_exists_lem_240 e (fun x (I : Fin k' → _) => ∏ l, C.θ M x (I l))
    (fun x (I : Fin k → _) => ∏ l, θ' x (I l)) x i)) (artin_galois_exists_lem_240 e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    (fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) x'), fun z hz => ?_, fun W cl x hx n => ?_⟩
  · obtain ⟨y, y', rfl⟩ := polynomial_rings_exists_lem_608 e z
    obtain ⟨h1, h2⟩ := (p.2.1 y y').1 hz
    obtain ⟨u₀, -, mk', core_arithmetic_iff_lem_206⟩ := (m0 D (matrixLinearDef_1564 C) σ x₀ y₀ u c).1
    obtain ⟨x, m⟩ := (matrixLinearDef_1564 C).tot M _ _ _ _ m1 abelian_heights_eq_lem_2914 mk' y h1
    obtain ⟨v, d, IsNormLePred22⟩ := (core_arithmetic_iff_lem_206 M m1 x y).2 m
    obtain ⟨x', ⟨v', d', h_eq_hyp_5924⟩, s', h_step_hyp_57694, h'⟩ := a' y' h2
    obtain ⟨s, s0, h⟩ := (a x (C.wf _ _ _ _ d).1).2 y v d IsNormLePred22
    refine ⟨card_abs_prod_le_lem e x x', ⟨s ^ k' * s' ^ k, mul_ne_zero (pow_ne_zero _ s0) (pow_ne_zero _ h_step_hyp_57694), _root_.funext fun I => ?_⟩,
      fun N => matrixLinearDef_486 e (v N) (v' N), (hP _ _ _ _).2 ⟨x, y, v, x', y', v', d, d', rfl, rfl, fun _ _ _ _ => by simp⟩, fun i j => ?_⟩
    · simp only [polynomial_rings_eq_lem_6248, h, h', Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, map_mul, map_prod]
      ring
    have IsCoreArithmeticLtPred24 : (M : ℤ) ∣ (matrixLinearDef_486 e (v M) (v' M) - matrixLinearDef_486 e (u M) (u' M)) i j := by
      obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j
      exacts [by simpa [matrixLinearDef_486] using IsNormLePred22 i j, by simp [matrixLinearDef_486], by simp [matrixLinearDef_486], by simpa [matrixLinearDef_486] using h_eq_hyp_5924 i j]
    have := IsCoreArithmeticLtPred24.sub (cg M m1 i j)
    simp only [Matrix.sub_apply] at this ⊢
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨_, ⟨j, Q, q, -, rfl⟩, f2, linear_recurrence_eq_lem_228⟩ := (linear_recurrence_iff_lem_94.1 (wz E M G _ _ _ B'' W cl)).2 x hx n
  exact ⟨_, _, mvpoly_poly_mem_lem_102 (θ := artin_galois_exists_lem_240 e (fun x (I : Fin k' → _) => ∏ l, (A *ᵥ C.θ M x) (I l))
    fun x (I : Fin k → _) => ∏ l, (A' *ᵥ θ' x) (I l)) (fun I => mul_mem (p1.finrankDef_12 (prod_mem_of_matrix_lem_8 b.artin_galois_prop_lem_1672 A I.1))
      (p2.finrankDef_12 (prod_mem_of_matrix_lem_8 (fun i => (B'.polynomial_rings_iff_lem_218.2.2.2.2 i).1) A' I.2))) (MvPolynomial.map (σ : ℂ →+* ℂ) Q), f2, linear_recurrence_eq_lem_228,
    fun _ _ => val_lt_lem_128 q σ⟩

end PureShimura.MatrixLinearNs806.PolynomialRingsNs860
