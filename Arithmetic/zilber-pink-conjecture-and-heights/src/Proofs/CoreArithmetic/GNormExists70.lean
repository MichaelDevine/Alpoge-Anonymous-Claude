import Proofs.MatrixLinear.GMul
set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.G
open Matrix Complex Filter Topology Metric
open PureShimura.L
theorem norm_exists_lem_70 (hc : Lie.IsFinrankClosedConvexExistsPred) (coe : Lie.CoreArithmeticNs1244) (aut : N.IsArtinGaloisExistsPred448) (cone : IsDiffAbsExistsPred) : IsCardNormExistsPred6 := by
  intro D b x h hP
  obtain ⟨g, N, d, W, g₁, hd, h_integrable_hyp_114, h1, h2, h3⟩ := sum_eq_lem_20 hc coe aut cone D b x h hP
  obtain ⟨C, c, hg, hb⟩ := (cone D).2.2.2.2
  have ho : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hC : 0 ≤ C := (norm_nonneg _).trans (hg _ ho).2.2.2.2
  obtain ⟨w, hw1, hw⟩ := combinatorics_graph_exists_of_matrix_lem_4 (W.map (Int.castRingHom ℝ))
  obtain ⟨a, polynomial_rings_lt_lem_106, ha⟩ := combinatorics_graph_exists_of_matrix_lem_4 g₁
  let β : ℝ → ℝ → ℝ := fun u S => Fintype.card (Fin N → Fin D.n) * w *
    (Fintype.card (Fin D.n) * (Fintype.card (Fin D.n) * a * (C * (1 + u))) * (C * S)) ^ Fintype.card (Fin N)
  let Λ : ℝ → ℝ := fun S => C * S ^ c * (Fintype.card (Fin N → Fin D.n) * β ‖D.y₀‖ S * β ‖D.y₀‖ S * d.factorial)
  let Z : ℝ → ℝ := fun S => (1 + S ^ 2 * (C * S ^ c)) * β (C * (S ^ 2 * Λ S)) S
  have k : ∀ {t : ℝ}, 0 ≤ t → ArtinGaloisNs42 (fun S : ℝ => S) fun _ => t := ArtinGaloisNs42.const
  have pβ : ∀ f : ℝ → ℝ, ArtinGaloisNs42 (fun S => S) f → ArtinGaloisNs42 (fun S => S) fun S => β (f S) S := fun f hf =>
    (k (by positivity)).mul ((((k (Nat.cast_nonneg _)).mul ((k (by positivity)).mul ((k hC).mul hf.det_ne_zero_lem))).mul
      ((k hC).mul ArtinGaloisNs42.polynomial_rings_eq_lem_6)).pow _)
  have mvpoly_poly_eq_lem_222 : ArtinGaloisNs42 (fun S : ℝ => S) fun S => C * S ^ c := (k hC).mul (ArtinGaloisNs42.polynomial_rings_eq_lem_6.pow c)
  have h_step_hyp_31368 : ArtinGaloisNs42 (fun S => S) Λ := mvpoly_poly_eq_lem_222.mul ((((k (Nat.cast_nonneg _)).mul (pβ _ (k (norm_nonneg _)))).mul
    (pβ _ (k (norm_nonneg _)))).mul (k (Nat.cast_nonneg _)))
  have h_step_hyp_54236 : ArtinGaloisNs42 (fun S => S) Z := ((ArtinGaloisNs42.polynomial_rings_eq_lem_6.pow 2).mul mvpoly_poly_eq_lem_222).det_ne_zero_lem.mul (pβ _ ((k hC).mul ((ArtinGaloisNs42.polynomial_rings_eq_lem_6.pow 2).mul h_step_hyp_31368)))
  obtain ⟨C₂, c₂, hC₂, IsConvexMeasureExistsPred82⟩ := ((k zero_le_three).mul h_step_hyp_54236.det_ne_zero_lem).pow (Fintype.card (Fin N → Fin D.n) * Fintype.card (Fin d))
  obtain ⟨_, _, -, h_diff_hyp⟩ := h_step_hyp_54236
  obtain ⟨C₁, c₁, hC₁, hΛ⟩ := h_step_hyp_31368
  have main : ∀ y ∈ D.X, ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → ∀ S, 1 + ‖y‖ ≤ S → 1 ≤ ‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖ ^ 2 * Λ S ∧
      (‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖ ≤ S → ArtinGaloisNs2372 ((W * rho (Fin N) γ.1).map (Int.castRingHom ℝ)) (Z S)) := fun y hy γ hγ S hS => by
    obtain ⟨σ, p, k, q, R, hσ, IsMvpolyPolyCoeffEventuallyPred, rk, coreArithmeticDef_224, hk, hq, hR, e1, e2, matrix_linear_eq_lem_9940⟩ := h3 y hy γ hγ
    have hS1 : 1 ≤ S := le_trans (le_add_of_nonneg_right (norm_nonneg _)) hS
    have core_arithmetic_lt_lem_330 : ∀ m u, CoreArithmeticNs1730 D m → ‖m *ᵥ D.y₀‖ ≤ u → ArtinGaloisNs2372 (W.map (Int.castRingHom ℝ) * rho (Fin N) (g₁ * m * q⁻¹)) (β u S) :=
      fun m u core_arithmetic_eq_lem_13686 hu => hw.mul ((ha.mul (B := m) fun i j => (hb m core_arithmetic_eq_lem_13686 i j).1.trans (by gcongr)).mul (B := q⁻¹)
        fun i j => (hb q coreArithmeticDef_224 i j).2.trans (by rw [hq]; gcongr)).rho
    have l1 := card_le_of_matrix_det_lem_4 hd _ (fun u v e => h_integrable_hyp_114 (by
      have := congrArg (· ᵥ* rho (Fin N) (artinGaloisDef_1108 ℂ γ⁻¹)) e
      simp only [Matrix.map_mul, mvpoly_poly_eq_lem_1212, vecMul_vecMul, Matrix.mul_assoc, ← matrix_eq_lem_1748] at this
      rwa [show γ.1.map (Int.castRingHom ℂ) * artinGaloisDef_1108 ℂ γ⁻¹ = 1 from (matrix_linear_eq_lem_8980 γ).1, abelian_heights_eq_zero_lem_150, Matrix.mul_one] at this)) hR
      (core_arithmetic_lt_lem_330 k _ rk (by rw [hk])) e2
    obtain ⟨core_arithmetic_le_lem_1694, -, -, IsWittSubspaceLtPred50, -⟩ := hg y hy
    obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, -⟩ := hg _ (IsMvpolyPolyCoeffEventuallyPred.2 _ ho)
    have hG : 1 ≤ C * S ^ c * matrixMatrixDef_4 D y := IsWittSubspaceLtPred50.trans (by gcongr)
    have h_ne_zero_hyp_1506 : 0 ≤ C * S ^ c := mul_nonneg hC (pow_nonneg (zero_le_one.trans hS1) _)
    have h_le_hyp_6862 := (hΛ S hS1).1
    have hj := norm_nonneg (D.detDef_26 (g * IsAbsPropPred2 D γ) y)
    generalize ‖D.detDef_26 (g * IsAbsPropPred2 D γ) y‖ = j at *
    have sqrtNormIntegralDef : 1 ≤ j ^ 2 * matrixMatrixDef_4 D (p *ᵥ D.y₀) * Λ S := by
      rw [matrix_linear_eq_lem_9940]
      exact (one_le_mul_of_one_le_of_one_le l1 hG).trans_eq (by simp only [Λ]; ring)
    refine ⟨sqrtNormIntegralDef.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) p2) h_le_hyp_6862), fun h_mem_hyp_3684 i l => ?_⟩
    have core_arithmetic_le_lem_1308 : σ ^ 2 ≤ S ^ 2 * (C * S ^ c) :=
      calc σ ^ 2 ≤ σ ^ 2 * (C * S ^ c * matrixMatrixDef_4 D y) := le_mul_of_one_le_right (sq_nonneg _) hG
        _ = j ^ 2 * matrixMatrixDef_4 D (p *ᵥ D.y₀) * (C * S ^ c) := by rw [matrix_linear_eq_lem_9940]; ring
        _ ≤ S ^ 2 * 1 * (C * S ^ c) :=
          mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hj h_mem_hyp_3684 2) p2 p1.le (sq_nonneg _)) h_ne_zero_hyp_1506
        _ = _ := by rw [mul_one]
    have core_arithmetic_le_lem_2090 : ‖p *ᵥ D.y₀‖ ≤ C * (S ^ 2 * Λ S) :=
      calc _ ≤ ‖p *ᵥ D.y₀‖ * (j ^ 2 * matrixMatrixDef_4 D (p *ᵥ D.y₀) * Λ S) := le_mul_of_one_le_right (norm_nonneg _) sqrtNormIntegralDef
        _ = ‖p *ᵥ D.y₀‖ * matrixMatrixDef_4 D (p *ᵥ D.y₀) * (j ^ 2 * Λ S) := by ring
        _ ≤ _ := mul_le_mul core_arithmetic_ne_zero_lem_70 (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hj h_mem_hyp_3684 2) h_le_hyp_6862) (mul_nonneg (sq_nonneg _) h_le_hyp_6862) hC
    rw [e1, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hσ]
    exact mul_le_mul (by nlinarith only [sq_nonneg (σ - 1), hσ, core_arithmetic_le_lem_1308]) (core_arithmetic_lt_lem_330 p _ IsMvpolyPolyCoeffEventuallyPred core_arithmetic_le_lem_2090 i l) (abs_nonneg _)
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) h_ne_zero_hyp_1506))
  have fin : ∀ S, 1 ≤ S → C₁ * S ^ c₁ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧ C₂ * S ^ c₂ ≤ C₁ * C₂ * S ^ (c₁ + c₂) ∧
      1 ≤ C₁ * S ^ c₁ := fun S hS => by
    have a1 := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ (n := c₁) hS)
    have a2 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ (n := c₂) hS)
    rw [pow_add, mul_mul_mul_comm]
    exact ⟨le_mul_of_one_le_right (by linarith) a2, le_mul_of_one_le_left (by linarith) a1, a1⟩
  refine ⟨g, C₁ * C₂, c₁ + c₂, h1, fun y hy => ⟨fun γ hγ => ?_, fun T hT s hs => ?_⟩⟩
  · have hS : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    obtain ⟨f1, -, linear_recurrence_eq_lem_228⟩ := fin _ hS
    have l1 := (main y hy γ hγ _ le_rfl).1.trans (mul_le_mul_of_nonneg_left (hΛ _ hS).2 (sq_nonneg _))
    refine le_trans ((one_le_sq_iff₀ (by positivity)).1 (l1.trans ?_)) (mul_le_mul_of_nonneg_right f1 (norm_nonneg _))
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ linear_recurrence_eq_lem_228 two_ne_zero) (sq_nonneg _)
  · choose! γ hγ using hs
    have hS0 : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hS : 1 ≤ (1 + ‖y‖) * T := one_le_mul_of_one_le_of_one_le hS0 hT
    refine ((card_le_of_matrix_lem_2 s (fun φ => W * rho (Fin N) (γ φ).1) (fun φ hφ φ' hφ' e => ?_) (le_add_of_nonneg_right (h_diff_hyp _ hS).1)
      fun φ hφ i l => ?_).trans (IsConvexMeasureExistsPred82 _ hS).2).trans (fin _ hS).2.1
    · exact (hγ φ hφ).2.1.trans ((congrArg (fun (F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (x : D.X) => F x.1) (h2 (γ φ) (γ φ') e)).trans
        (hγ φ' hφ').2.1.symm)
    · exact ((main y hy _ (hγ φ hφ).1 _ (le_mul_of_one_le_right (by linarith) hT)).2
        ((hγ φ hφ).2.2.trans (le_mul_of_one_le_left (by linarith) hS0)) i l).trans (le_add_of_nonneg_left zero_le_one)

end PureShimura.CombinatoricsGraphNs1064.G
