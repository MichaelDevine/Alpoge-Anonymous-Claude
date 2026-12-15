import Proofs.CombinatoricsGraph.CoreArithmeticNs3500MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
open Matrix Complex Filter Topology Metric PureShimura.H PureShimura.Z
open PureShimura.Z.CoreArithmeticNs3500 (row diff_det_deriv_eq_lem_2 diff_eq_of_matrix_lem_34 polynomial_rings_mem_lem_506 matrix_linear_eq_of_deriv_inj_lem core_arithmetic_le_lem_2380 sum_eq_of_diff_lem)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred matrixMatrixDef_4 CoreArithmeticNs1730)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
variable {κ : Type} [Fintype κ] {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω)
include hA
theorem matrix_linear_prop_of_matrix_lem (lo : Z.IsMatrixLinearLePred112) (hr : IsMvpolyPolyDetMemPred) (wr : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (cn : IsDiffAbsExistsPred) {𝒯 : Finset (Finset κ)} {k : ℕ} (b : D.Base 3 θ 𝒯)
    (polynomial_rings_iff_lem_218 : ∀ i, D.ArtinGaloisNs1316 3 k fun y => θ y i) {v₁ : LinearRecurrenceNs138 c.N} (h₁ : v₁ ∈ c.Ω) (a : D.MatrixLinearNs1498) : ∃ E : ℝ, ∀ t (r : ℝ)
      (ρ : κ → LinearRecurrenceNs138 c.N → κ → ℂ), CoreArithmeticNs1730 D t → t *ᵥ c.pt v₁ ∈ a.set → r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) →
      (∀ i, ∀ v ∈ c.Ω, ρ i v = linear_recurrence_le_lem θ i (t *ᵥ c.pt v)) → ∃ (i₀ : κ) (I : Fin c.N → κ), (∀ i, ‖ρ i₀ v₁ i‖ ≤ 1) ∧
        AnalyticOnNhd ℂ (fun v => ρ i₀ v ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, θ (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖ρ i₀ v‖ ≤ 3) ∧
          r ≤ ‖(fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det‖ := by
  classical
  have x₁ := (c.bij.1 v₁ h₁).1
  obtain ⟨C₁, l₁⟩ := lo D 3 κ _ _ a three_pos polynomial_rings_iff_lem_218 fun y hy => Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨C₂, l₂⟩ := lo D 3 (Fin (c.N + 1) → κ) _ (fun J y => (of fun j => row c θ y (J j)).det) a three_pos
    (fun J => wr D c 3 k (fun j y => θ y (J j)) fun j => polynomial_rings_iff_lem_218 _) fun y hy => by
      obtain ⟨i, z⟩ := Function.ne_iff.1 (b.model.ne y hy)
      obtain ⟨I, hI⟩ := ComplexAnalyticNs6.artin_galois_eq_lem_7100 b hA (c₀ := i) (c.bij.2 y hy).1 (by rwa [(c.bij.2 y hy).2.1])
      exact ⟨_, (diff_det_deriv_eq_lem_2 hA hy z I).2.trans_ne (mul_ne_zero (pow_ne_zero _ z) (LinearMap.isUnit_det _
        ((LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot.2 hI))).ne_zero)⟩
  obtain ⟨B, e, WittSubspaceNs1172, hB⟩ := diff_eq_of_matrix_lem_34 b.artin_galois_prop_lem_1672
  obtain ⟨δ, δ0, s, K, -, IsTensorLiouvilleLePred, submoduleMatrixSubmoduleDef⟩ := CombinatoricsGraphNs1064.P.sum_ne_zero_of_abs_lem c h₁
  obtain ⟨R, hR⟩ := IsTensorLiouvilleLePred.isBounded.exists_norm_le
  obtain ⟨S, hS⟩ := CombinatoricsGraphNs1064.P.core_arithmetic_le_lem_104 (D := CombinatoricsGraphNs1064.P.IsCoreArithmeticEqPred2272 x₁)
  obtain ⟨C, n, g, -⟩ := (cn D).2.2.2.2
  obtain ⟨G, MatrixLinearNs1222, hG⟩ : ∃ G : ℝ, 0 < G ∧ ∀ t, CoreArithmeticNs1730 D t → ∀ v ∈ ball v₁ δ,
      ‖θ (t *ᵥ c.pt v)‖ ≤ G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e := ⟨B * (1 + D.n * (|S| * |R|)) ^ e, by positivity, fun t mvpoly_poly_tot_deg_exists_lem_18 v core_arithmetic_eq_lem_15176 => by
    rw [mul_assoc, ← mul_pow, add_mul, one_mul]
    refine (hB _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v (s core_arithmetic_eq_lem_15176)).1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add (CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (PolynomialRingsNs1000.matrix_card_abs_le_lem_10
        (K := |S| * (1 + ‖t *ᵥ c.pt v₁‖)) (fun i j => (hS t mvpoly_poly_tot_deg_exists_lem_18.1 i j).1.trans (mul_le_mul_of_nonneg_right
          (le_abs_self S) (by positivity))) _ i).trans ?_)) e) (by positivity))
    rw [mul_assoc (D.n : ℝ), mul_right_comm |S| |R|]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hR _ (submoduleMatrixSubmoduleDef core_arithmetic_eq_lem_15176)).trans (le_abs_self R)) (by positivity))
      (by positivity)⟩
  refine ⟨max (C₁ + e + Fintype.card κ * (4 * G) / δ) (C₂ + (e * (c.N + 1) + n : ℕ) +
    Fintype.card (Fin (c.N + 1) → κ) * (c.N + 1 : ℕ) * B ^ (c.N + 1) * (1 + |C|)), fun t r ρ mvpoly_poly_tot_deg_exists_lem_18 m le hρ => ?_⟩
  have matrix_linear_eq_lem_6810 : ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => θ (t *ᵥ c.pt v) i) v := fun i v core_arithmetic_eq_lem_15176 =>
    ((hA i _ (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (hr D c t mvpoly_poly_tot_deg_exists_lem_18 v core_arithmetic_eq_lem_15176).1).congr
      ((c.op.1.eventually_mem core_arithmetic_eq_lem_15176).mono fun v core_arithmetic_eq_lem_15176 => congrArg (θ · i) (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v core_arithmetic_eq_lem_15176).1)).2.1)
  have x := polynomial_rings_mem_lem_506 m
  have ne := b.model.ne _ x
  obtain ⟨i₀, -, IsMatrixLinearLePred76⟩ := Finset.univ.exists_max_image (fun i => ‖θ (t *ᵥ c.pt v₁) i‖)
    ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_step_hyp_25772 := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => IsMatrixLinearLePred76 i (Finset.mem_univ _)
  have z := norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_step_hyp_25772)
  obtain ⟨I, hI⟩ := matrix_linear_eq_of_deriv_inj_lem (row c θ (t *ᵥ c.pt v₁)) (i₀ := i₀) z fun i => IsMatrixLinearLePred76 i (Finset.mem_univ _)
  have mono : ∀ {E E' s : ℝ}, r ≤ Real.exp (-(E * (1 + ‖t *ᵥ c.pt v₁‖))) → E' ≤ E →
      Real.exp (-(E' * (1 + ‖t *ᵥ c.pt v₁‖))) ≤ s → r ≤ s := fun a l b =>
    a.trans ((Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right l (by positivity)))).trans b)
  have r1 : r ≤ ‖θ (t *ᵥ c.pt v₁)‖ * δ / (4 * (G * (1 + ‖t *ᵥ c.pt v₁‖) ^ e)) := mono le (le_max_left _ _)
    (core_arithmetic_le_lem_2380 ((l₁ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => norm_le_pi_norm (θ (t *ᵥ c.pt v₁)) i).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ]; field_simp))) (by positivity) (by positivity) (norm_nonneg _))
  have linear_recurrence_eq_lem_486 := fun v (core_arithmetic_eq_lem_15176 : v ∈ ball v₁ r) => sum_eq_of_diff_lem (F := fun v => θ (t *ᵥ c.pt v)) (differentiableOn_pi.2 fun i v core_arithmetic_eq_lem_15176 =>
    (matrix_linear_eq_lem_6810 i v (s core_arithmetic_eq_lem_15176)).differentiableAt.differentiableWithinAt) (hG t mvpoly_poly_tot_deg_exists_lem_18) δ0 h_step_hyp_25772 ne ((mem_ball.1 core_arithmetic_eq_lem_15176).trans_le r1)
  refine ⟨i₀, I, fun i => ?_, fun v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 => ⟨(linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).2.1, (congrArg norm (hρ _ v (s (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).1))).trans_le (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).2.2⟩,
    mono le (le_max_right _ _) (core_arithmetic_le_lem_2380 ((l₂ _ m).trans ((Finset.sum_le_card_nsmul _ _ _ fun J _ => hI J).trans ?_))
      (norm_nonneg _) (by positivity) (norm_nonneg _))⟩
  · rw [hρ _ _ h₁]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (IsMatrixLinearLePred76 i (Finset.mem_univ _)) (norm_nonneg _))
  · have w := s (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).1
    exact (analyticAt_pi_iff.2 fun p => (matrix_linear_eq_lem_6810 (I p) v w).fun_div (matrix_linear_eq_lem_6810 i₀ v w) (linear_recurrence_eq_lem_486 v core_arithmetic_eq_lem_15176).2.1).congr
      ((c.op.1.eventually_mem w).mono fun v w => (congrArg (· ∘ I) (hρ i₀ v w)).symm)
  obtain ⟨d, e1⟩ := diff_det_deriv_eq_lem_2 hA x z I
  have e2 : (fderiv ℂ (fun v => ρ i₀ v ∘ I) v₁).det * D.detDef_26 (t.map ofReal) (c.pt v₁) =
      (fderiv ℂ (fun v p => linear_recurrence_le_lem θ i₀ (c.pt v) (I p)) (c.cd (t *ᵥ c.pt v₁))).det := by
    rw [((HasFDerivAt.comp (f := fun v => c.cd (t *ᵥ c.pt v)) v₁ d.hasFDerivAt
      (hr D c t mvpoly_poly_tot_deg_exists_lem_18 v₁ h₁).1.differentiableAt.hasFDerivAt).congr_of_eventuallyEq (f₁ := fun v => ρ i₀ v ∘ I)
        ((c.op.1.eventually_mem h₁).mono fun v w => congrArg (· ∘ I) ((hρ i₀ v w).trans
          (congrArg _ (c.bij.2 _ (mvpoly_poly_tot_deg_exists_lem_18.2 _ (c.bij.1 v w).1)).2.1.symm)))).fderiv]
    exact (congrArg (· * _) (LinearMap.det_comp _ _)).trans ((mul_assoc _ _ _).trans
      ((congrArg _ (hr D c t mvpoly_poly_tot_deg_exists_lem_18 v₁ h₁).2).trans (mul_one _)))
  have matrix_linear_eq_lem_9940 := ((cn D).1 _ (PolynomialRingsNs1000.det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1) _ x₁ _ (PolynomialRingsNs1000.combinatorics_graph_eq_lem_684 mvpoly_poly_tot_deg_exists_lem_18 x₁)).2.2
  rw [show (t.map ofReal).map star = t.map ofReal from Matrix.ext fun _ _ => conj_ofReal _,
    nonsing_inv_mul_cancel_right _ _ (PolynomialRingsNs1000.det_eq_lem_268 mvpoly_poly_tot_deg_exists_lem_18.1).1] at matrix_linear_eq_lem_9940
  replace matrix_linear_eq_lem_9940 := matrix_linear_eq_lem_9940.trans_le (g _ x₁).2.1
  rw [e1, ← e2, nsmul_eq_mul, Finset.card_univ, norm_mul, norm_mul, norm_pow]
  have ideal_zmod_eventually_lem := norm_nonneg (D.detDef_26 (t.map ofReal) (c.pt v₁))
  have g1 := (g _ x).2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C)
    (by positivity)) (g _ x).1.le)
  have t1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm _ i₀).trans (hB _ x)) (c.N + 1)
  have abelianHeightsDef_260 := CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 (t *ᵥ c.pt v₁)
  generalize ‖D.detDef_26 (t.map ofReal) (c.pt v₁)‖ = j at matrix_linear_eq_lem_9940 ideal_zmod_eventually_lem ⊢
  generalize 1 + ‖t *ᵥ c.pt v₁‖ = w at g1 t1 abelianHeightsDef_260 ⊢
  have mvpolyPolyDef_950 : j ≤ (1 + |C|) * w ^ n := by
    have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (by positivity : 0 ≤ |C| * w ^ n)
    have := mul_le_mul_of_nonneg_right g1 (sq_nonneg j)
    have := one_le_pow₀ (n := n) abelianHeightsDef_260
    linarith [sq_nonneg (j - 1)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul t1 (mul_le_mul_of_nonneg_left mvpolyPolyDef_950
    (norm_nonneg _)) (by positivity) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
  ring

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1072
