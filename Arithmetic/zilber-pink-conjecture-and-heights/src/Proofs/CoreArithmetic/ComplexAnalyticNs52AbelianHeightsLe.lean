import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.CombinatoricsGraph.CoreArithmeticNs3500MatrixLinearEq
import Proofs.MatrixLinear.PolynomialRingsNs1000MatrixLinearEq

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs52
open PureShimura PureShimura.Z Matrix Filter Topology Metric
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)

theorem abelian_heights_le_lem_14 {a u : ℕ} {E μ b : ℝ} (a1 : 1 ≤ a) (PolynomialRingsNs1206 : 0 ≤ E) (core_arithmetic_ne_zero_lem_264 : 0 ≤ μ) (h : E ≤ a * Real.exp (-(μ / a))) (l : (u * (a * a) : ℕ) ≤ b) :
    E / b * (u * (1 + μ)) ≤ 1 := by
  have a2 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 a1
  have k : 1 + μ ≤ a * Real.exp (μ / a) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have := mul_le_mul h k (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [div_mul_eq_mul_div, mul_left_comm]
  push_cast at l
  exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left this u.cast_nonneg).trans l) (le_trans (by positivity) l)
theorem core_arithmetic_prop_lem_598 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {R a u b : ℕ} (n : D.n ≤ a) (MatrixLinearNs2466 : R ≤ a) (a1 : 1 ≤ a) (artinGaloisDef_260 : a ≤ u)
    (u1 : a * (a * (1 + a) * (1 + a)) ≤ u) (core_arithmetic_eq_lem_20322 : (a * (1 + a)) ^ a ≤ u) (l : (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ b)
    (jac : IsDetDerivNormExistsPred R a C) (nu : IsNormLePred50 a C) (up : IsExpNormExistsPred20 a C) (ch : IsComplexAnalyticExistsPred38 D R a) (sz : IsNormAbsEqZeroPred D a) : IsAnalyticDetDerivExistsPred2 R b C := fun c artinGaloisDef_92 x m t r mvpoly_poly_tot_deg_exists_lem_18 coreArithmeticDef_1504 => by
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  obtain ⟨-, c1, -⟩ := (ch.2 c artinGaloisDef_92).2.2 x m.1
  obtain ⟨x0, x1, -⟩ := c.bij.2 x m.1
  have xa : ‖x‖ ≤ a := m.2.trans (Nat.cast_le.2 MatrixLinearNs2466)
  have y := mvpoly_poly_tot_deg_exists_lem_18.2 _ m.1
  obtain ⟨γ, g, -, -, -, e⟩ := up _ y
  have g' := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 g
  obtain ⟨s, matrixLinearDef_666, mv⟩ : ∃ s, CoreArithmeticNs1730 D s ∧ ∀ y, s *ᵥ y = arithmeticAction γ (t *ᵥ y) := ⟨_, PolynomialRingsNs1000.det_eq_lem_216 (PolynomialRingsNs1000.det_eq_lem_310 g') mvpoly_poly_tot_deg_exists_lem_18, fun y => (mulVec_mulVec _ _ _).symm⟩
  have par : ∀ z ∈ D.X, ∀ i, linear_recurrence_le_lem (C.θ 3) i (t *ᵥ z) = linear_recurrence_le_lem (C.θ 3) i (s *ᵥ z) ∧ (C.θ 3 (s *ᵥ z) i ≠ 0 → C.θ 3 (t *ᵥ z) i ≠ 0) := fun z w i => by
    obtain ⟨q, q0, e⟩ := (B.sep _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ w) _ (CombinatoricsGraphNs1064.P.polynomial_rings_mem_lem_578 g' (mvpoly_poly_tot_deg_exists_lem_18.2 _ w))).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact ⟨funext fun j => by simp only [linear_recurrence_le_lem, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ q0],
      fun z o => z (by rw [e, Pi.smul_apply, o, smul_zero])⟩
  have matrix_linear_eq_lem_6810 : ∀ t, CoreArithmeticNs1730 D t → ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => C.θ 3 (t *ᵥ c.pt v) i) v := fun t mvpoly_poly_tot_deg_exists_lem_18 i v core_arithmetic_eq_lem_15176 =>
    (((artin_galois_prop_lem_1672 _).1 (B.artin_galois_prop_lem_1672 i).1 _ (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (PolynomialRingsNs1000.matrix_det_eq_lem_218 D c t mvpoly_poly_tot_deg_exists_lem_18 v core_arithmetic_eq_lem_15176).1).congr
      ((c.op.1.eventually_mem core_arithmetic_eq_lem_15176).mono fun v core_arithmetic_eq_lem_15176 => congrArg (C.θ 3 · i) (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)).2.1)
  rw [← mv] at e
  have y' := matrixLinearDef_666.2 _ m.1
  have ne := B.model.ne _ y'
  obtain ⟨i₀, -, IsMatrixLinearLePred76⟩ := Finset.univ.exists_max_image (fun i => ‖C.θ 3 (s *ᵥ x) i‖) ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_step_hyp_25772 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => IsMatrixLinearLePred76 i (Finset.mem_univ _)
  have one : ∀ i, ‖linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1 := fun i => by
    rw [(par x m.1 i₀).1]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (IsMatrixLinearLePred76 i (Finset.mem_univ _)) (norm_nonneg _))
  obtain ⟨I, hI⟩ := jac c artinGaloisDef_92 x m t i₀ mvpoly_poly_tot_deg_exists_lem_18 one ((par x m.1 i₀).2 (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_step_hyp_25772)))
  have PolynomialRingsNs1206 : 0 ≤ core_arithmetic_exists_lem_920 C (t *ᵥ x) := CoreArithmeticNs3500.card_le_lem_1208
  have w := abelian_heights_le_lem_14 a1 PolynomialRingsNs1206 (norm_nonneg _) e (Nat.cast_le.2 l)
  have l' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos a1 a1)).trans l
  have polynomial_rings_lt_lem_158 : 0 ≤ core_arithmetic_exists_lem_920 C (t *ᵥ x) / b := by positivity
  have abelianHeightsDef_260 := (le_mul_of_one_le_right polynomial_rings_lt_lem_158 (norm_le_lem_1206 (a1.trans (Nat.le_add_right _ _)))).trans w
  have p1 : 0 < mvpoly_poly_coeff_ne_zero_lem a x := norm_le_lem_444
  have p2 : 0 < mvpoly_poly_coeff_ne_zero_lem ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x) := norm_le_lem_444
  have r1 : r ≤ ‖C.θ 3 (s *ᵥ x)‖ * (mvpoly_poly_coeff_ne_zero_lem a x)⁻¹ / (4 * mvpoly_poly_coeff_ne_zero_lem ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) := by
    have k := pow_le_one₀ (n := a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) (by positivity) w
    have linear_recurrence_eq_lem_486 : 4 * mvpoly_poly_coeff_ne_zero_lem a x ≤ mvpoly_poly_coeff_ne_zero_lem (4 * u) (s *ᵥ x) := le_trans (by push_cast; linarith [artin_galois_le_lem_3524 xa core_arithmetic_eq_lem_20322]) (core_arithmetic_le_lem_3840 (by omega))
    have linear_recurrence_eq_lem_500 := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left linear_recurrence_eq_lem_486 p2.le).trans (artin_galois_eq_lem_318 le_rfl)) (norm_le_lem_444 (b := a) (y := s *ᵥ x)).le).trans
      (artin_galois_eq_lem_318 le_rfl)
    rw [mul_pow] at k
    have linear_recurrence_eq_lem_320 := ((mul_le_mul (coreArithmeticDef_1504.trans_le (pow_le_pow_of_le_one polynomial_rings_lt_lem_158 abelianHeightsDef_260 l')) linear_recurrence_eq_lem_500 (mul_pos norm_le_lem_444 (by positivity)).le (by positivity)).trans k).trans
      (nu _ y').2
    rw [mul_left_comm] at linear_recurrence_eq_lem_320
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact le_of_eq_of_le (by ring) (le_of_mul_le_mul_left linear_recurrence_eq_lem_320 norm_le_lem_444)
  have linear_recurrence_eq_lem_486 := fun v (core_arithmetic_eq_lem_15176 : v ∈ ball (c.cd x) r) => CoreArithmeticNs3500.sum_eq_of_diff_lem (F := fun v => C.θ 3 (s *ᵥ c.pt v)) (i₀ := i₀) (δ := (mvpoly_poly_coeff_ne_zero_lem a x)⁻¹)
    (P := mvpoly_poly_coeff_ne_zero_lem ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) (v₁ := c.cd x) (differentiableOn_pi.2 fun i v core_arithmetic_eq_lem_15176 =>
    (matrix_linear_eq_lem_6810 s matrixLinearDef_666 i v (c1 v (ball_subset_closedBall core_arithmetic_eq_lem_15176)).1).differentiableAt.differentiableWithinAt) (fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨v1, v2⟩ := c1 v (ball_subset_closedBall core_arithmetic_eq_lem_15176)
      have v3 : ‖c.pt v‖ ≤ 1 + a := (norm_le_insert' _ x).trans ((add_comm _ _).trans_le (add_le_add (v2.trans
        ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 core_arithmetic_eq_lem_15176).le p1.le).trans_eq (mul_inv_cancel₀ p1.ne'))) xa))
      refine (nu _ (matrixLinearDef_666.2 _ (c.bij.1 v v1).1)).1.trans (core_arithmetic_le_of_norm_lem_10 (a := u) ((pi_norm_le_iff_of_nonneg norm_le_lem_444.le).2 fun i =>
        (PolynomialRingsNs1000.matrix_card_abs_le_lem_10 ((sz.1 x m.1).2.2 s matrixLinearDef_666.1) _ i).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 u1) (by positivity)).trans
          (norm_le_lem_900 (y := s *ᵥ x) (a1.trans artinGaloisDef_260))))) le_rfl)
      refine (mul_le_mul (Nat.cast_le.2 n) (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl xa)
        (by positivity)) a.cast_nonneg) v3 (norm_nonneg _) (by positivity)) (by positivity) a.cast_nonneg).trans_eq ?_
      push_cast; ring) (inv_pos.2 p1) (by rwa [x1]) (by rwa [x1]) ((mem_ball.1 core_arithmetic_eq_lem_15176).trans_le (by rw [x1]; exact r1))
  have linear_recurrence_eq_lem_500 : ∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖linear_recurrence_le_lem (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3 := fun v core_arithmetic_eq_lem_15176 =>
    have o := (c1 v (ball_subset_closedBall (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).1)).1
    ⟨o, (par _ (c.bij.1 v o).1 i₀).2 (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).2.1, (congrArg norm (par _ (c.bij.1 v o).1 i₀).1).trans_le (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).2.2⟩
  have matrixLinearDef_184 : a ≤ b := (Nat.le_add_right _ _).trans l'
  exact ⟨i₀, I, coreArithmeticDef_1504.trans_le (pow_le_one₀ polynomial_rings_lt_lem_158 abelianHeightsDef_260), one, fun v core_arithmetic_eq_lem_15176 => analyticAt_pi_iff.2 fun p =>
    (matrix_linear_eq_lem_6810 t mvpoly_poly_tot_deg_exists_lem_18 _ v (linear_recurrence_eq_lem_500 v core_arithmetic_eq_lem_15176).1).div (matrix_linear_eq_lem_6810 t mvpoly_poly_tot_deg_exists_lem_18 _ v (linear_recurrence_eq_lem_500 v core_arithmetic_eq_lem_15176).1) (linear_recurrence_eq_lem_500 v core_arithmetic_eq_lem_15176).2.1, linear_recurrence_eq_lem_500, coreArithmeticDef_1504.trans_le ((pow_le_pow_of_le_one polynomial_rings_lt_lem_158 abelianHeightsDef_260 matrixLinearDef_184).trans
      ((pow_le_pow_left₀ polynomial_rings_lt_lem_158 (div_le_div_of_nonneg_left PolynomialRingsNs1206 (Nat.cast_pos.2 a1) (Nat.cast_le.2 matrixLinearDef_184)) a).trans hI))⟩
theorem card_prod_le_lem_38 {a : ℕ} (h : 3 ≤ a) : ∃ u, a ≤ u ∧ a * (a * (1 + a) * (1 + a)) ≤ u ∧ (a * (1 + a)) ^ a ≤ u ∧
    (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ PolynomialRingsNs274.tensorPower^[3] a := by
  have l := PolynomialRingsNs274.matrix_linear_exists_lem_1464 a
  have l1 := PolynomialRingsNs274.matrix_linear_exists_lem_1464 (PolynomialRingsNs274.tensorPower a)
  have sqrtNormIntegralDef := PolynomialRingsNs274.sqrt_norm_sum_le_lem a
  have core_arithmetic_le_lem_1308 := PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (x := a) (a := a + 2) (b := 4) le_rfl (by omega)
  have core_arithmetic_le_lem_2090 := PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (x := PolynomialRingsNs274.tensorPower a) (a := a * (1 + a)) (b := a) (le_trans (Nat.mul_le_mul (by omega) (by omega))
    (sqrtNormIntegralDef.trans (Nat.le_add_right _ _))) (l.trans (Nat.le_add_right _ _))
  have core_arithmetic_le_lem_6338 : _ ≤ PolynomialRingsNs274.tensorPower^[3] a := PolynomialRingsNs274.artin_galois_le_of_nat_deg_lem (x := PolynomialRingsNs274.tensorPower (PolynomialRingsNs274.tensorPower a)) (b := 5) le_rfl (Nat.add_le_add_right (h.trans (l.trans l1)) 2)
  refine ⟨_, l.trans l1, le_trans (le_trans ?_ core_arithmetic_le_lem_1308) l1, core_arithmetic_le_lem_2090, le_trans ?_ core_arithmetic_le_lem_6338⟩
  · rw [show (a + 2) ^ 4 = (a + 2) * ((a + 2) * (a + 2) * (a + 2)) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  · have := l.trans l1
    generalize PolynomialRingsNs274.tensorPower (PolynomialRingsNs274.tensorPower a) = u at this
    exact (Nat.mul_le_mul (Nat.add_le_add this (Nat.add_le_add_right (Nat.mul_le_mul (show _ ≤ 3 * u + 1 by omega) (Nat.add_le_add_right this 1)) _))
      (Nat.mul_le_mul this this)).trans (Nat.le.intro (k := u ^ 5 + 7 * u ^ 4 + 31 * u ^ 3 + 79 * u ^ 2 + 80 * u + 32) (by ring))
theorem combinatorics_graph_eq_lem_1058 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (g : PolynomialRingsNs712 F) (jac : MvpolyPolyMatrixStruct36 F S) (nu : IsDetNormEqPred F S) (up : TensorLiouvilleNs96 F S) (ch : IsDiffExistsPred10 F) (sz : IsAbsNeZeroPred26 F) :
    complexAnalyticDef_108 (IsCombinatoricsGraphLePred60 F) S := fun D R b s l => by
  have MatrixLinearNs2466 : R ≤ F R := J.abs_le_of_mono_lem_12 g zero_le_one R
  have B : ContainsSpecialLinear (F R) := s.1.trans MatrixLinearNs2466
  obtain ⟨u, u0, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := card_prod_le_lem_38 (a := F R) (le_trans (by omega) B)
  exact core_arithmetic_prop_lem_598 finrankDef_12 (s.2.1.1.trans MatrixLinearNs2466) MatrixLinearNs2466 (le_trans (by omega) B) u0 u1 core_arithmetic_eq_lem_20322 (wittMvpolyPolyDef_84.trans ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 B).trans
    ((artin_galois_le_lem_1066 (i := 1) (k := 2) g R).trans (artin_galois_le_lem_1132 g l)))) (jac D R _ s le_rfl) (nu D R _ s le_rfl) (up D R _ s le_rfl) (ch D R _ s le_rfl)
      (sz D R _ s le_rfl)
end PureShimuraBounds.PolynomialRingsNs736.ComplexAnalyticNs52
