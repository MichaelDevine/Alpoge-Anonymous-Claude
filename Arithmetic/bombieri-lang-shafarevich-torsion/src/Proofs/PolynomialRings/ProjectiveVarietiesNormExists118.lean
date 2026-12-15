import Proofs.PolynomialRings.ProjectiveVarietiesExpLePred14
import Proofs.PolynomialRings.PolynomialRingsNs142AbelianHeightsLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs66NormEq

open MvPolynomial Metric Filter Topology Arithmetic2 Arithmetic2.Hyperbolic

namespace ProjectiveVarieties
open ComplexAnalyticNs66

theorem norm_exists_lem_118 : IsAbsExistsPred228 → IsMatrixLinearFrequentlyPred2 → IsExpLePred14 → IsNormEventuallyPred6 → IsNormExistsPred2 → IsContNormEventuallyPred := by
  intro polynomial_rings_eq_lem_2330 dp core_arithmetic_eq_lem_17954 submoduleDef_248 cp E _ _ p m A τ δ₀ δ y mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 W π B c ⟨φ₀, p0⟩ matrixLinearDef_1292 sh
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ φ : A →ₐ[ℂ] ℂ, ∃ R, 1 ≤ R ∧ ∀ i, ‖φ (y i)‖ ≤ R := fun φ => ⟨1 + ‖fun i => φ (y i)‖, le_add_of_nonneg_right (norm_nonneg _),
    fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have CoreArithmeticNs2152 : ∀ φ, 0 ≤ W φ := fun φ => let ⟨R, a, b⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 φ; (matrixLinearDef_1292 φ R a b).1
  have den : ∀ g : A, g ≠ 0 → ∃ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 ∧ 0 < W φ := fun g matrixLinearDef_936 => by
    obtain ⟨B₀, c₀, WittSubspaceNs1172, polynomial_rings_eq_lem_2330⟩ := polynomial_rings_eq_lem_2330 ℂ E p m A τ δ₀ δ y mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
    obtain ⟨R, ArtinGaloisNs1956, hR⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 φ₀
    obtain ⟨Φ, s, e, -⟩ := polynomial_rings_eq_lem_2330 φ₀ R ArtinGaloisNs1956 hR
    have m₀ := mem_ball_self (x := fun i => φ₀ (τ i)) (show 0 < (B₀ * R ^ c₀)⁻¹ by positivity)
    have ev := (sh _ Φ s _ m₀).1.eventually (lt_mem_nhds (show 0 < W (Φ fun i => φ₀ (τ i)) from e.symm ▸ p0))
    obtain ⟨w, hw⟩ := (((dp ℂ E p m A τ δ₀ δ y mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 g matrixLinearDef_936).2 _ Φ s _ m₀).and_eventually ev).exists
    exact ⟨Φ w, hw⟩
  have step : ∀ g₀ : A, g₀ ≠ 0 → (∃ f : A, f ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ f ≠ 0 → 0 < W φ) ∧ ((∀ φ : A →ₐ[ℂ] ℂ, φ g₀ ≠ 0 → 0 < W φ) →
      ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g) := fun g₀ h0 => by
    obtain ⟨Z, ev, g₁, B', c', g1, h1, h2, h3, h4⟩ := cp E p m A τ δ₀ δ y mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 g₀ h0
    obtain ⟨B'', d, -, hd⟩ := PolynomialRingsNs142.abelian_heights_le_lem_190 Z.matrix_linear_eq_lem_10600
    have u0 : ∀ q ∈ Z.matrix_linear_nonempty_lem_12, (eval q.1 Z.matrix_linear_eq_lem_10600 ^ ((d + c') * c))⁻¹ ≠ 0 := fun q hq => inv_ne_zero (pow_ne_zero _ hq.2)
    have matrix_linear_le_lem_368 : ∀ U t, Z.IsDiffOnDiffMemPred U t → ContinuousOn (fun ξ => W (ev (ξ, t ξ)) * ‖(eval ξ Z.matrix_linear_eq_lem_10600 ^ ((d + c') * c))⁻¹‖) U := fun U t s ξ hξ =>
      ((sh U _ (h2 U t s) ξ hξ).1.mul (matrix_linear_eq_lem_6810 Z.matrix_linear_eq_lem_10600 _ (s.2.2 ξ hξ).2).continuousAt.norm).continuousWithinAt
    obtain ⟨S, ⟨q₀, m₀, S0⟩, S1, CoreArithmeticNs2740⟩ := submoduleDef_248 p ((d + c') * c + c) Z (fun q => W (ev q) * ‖(eval q.1 Z.matrix_linear_eq_lem_10600 ^ ((d + c') * c))⁻¹‖) (fun q => π (ev q))
      (|B| * (|B''| + |B'|) ^ c)
      ⟨fun q _ => mul_nonneg (CoreArithmeticNs2152 _) (norm_nonneg _), by
        obtain ⟨φ, a, b⟩ := den g₁ g1
        obtain ⟨q, hq, rfl⟩ := h3 φ a
        exact ⟨q, hq, mul_pos b (norm_pos_iff.2 (u0 q hq))⟩, matrix_linear_le_lem_368, fun ε ε0 U t s =>
        ⟨⟨(((matrix_linear_le_lem_368 U t s).sup continuousOn_const).log fun ξ _ => (lt_max_of_lt_right ε0).ne').upperSemicontinuousOn,
          fun ξ _ => ⟨Real.log ε, .of_forall fun _ => Real.log_le_log ε0 (le_max_right _ _)⟩⟩,
        fun ξ hξ ψ a b v => core_arithmetic_eq_lem_17954 p _ ψ ξ v 0 (IsCoreArithmeticEqPred2 a ξ) b
          (log_exp_norm_eq_lem (W := fun ξ => W (ev (ξ, t ξ))) (matrix_linear_eq_lem_6810 Z.matrix_linear_eq_lem_10600 _ (s.2.2 ξ hξ).2) (u0 _ (s.2.2 ξ hξ)) ε0 v fun h => ((sh U _ (h2 U t s) ξ hξ).2.2 h).2 v)⟩⟩
      (fun U t s ξ hξ w => by
        obtain ⟨C, hC⟩ := (sh U _ (h2 U t s) ξ hξ).2.1 ((mul_eq_zero.1 w).resolve_right (norm_ne_zero_iff.2 (u0 _ (s.2.2 ξ hξ))))
        exact norm_eventually_of_cont_lem (W := fun ξ => W (ev (ξ, t ξ))) (matrix_linear_eq_lem_6810 Z.matrix_linear_eq_lem_10600 _ (s.2.2 ξ hξ).2).continuousAt hC)
      fun q hq => submodule_mem_lem_284 hq.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h1 q hq).2 (hd q.1) fun R a b => (matrixLinearDef_1292 (ev q) R a b).2
    obtain ⟨f, g, -, e, linear_recurrence_eq_lem_96⟩ := h4 S
    have linear_recurrence_eq_lem_96 : f ≠ 0 := fun h => S0 (linear_recurrence_eq_lem_96 h q₀ m₀)
    refine ⟨⟨f * g₁, mul_ne_zero linear_recurrence_eq_lem_96 g1, fun φ h => ?_⟩, fun pos => ?_⟩
    · rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨q, hq, rfl⟩ := h3 φ h.2
      refine (CoreArithmeticNs2152 _).lt_of_ne' fun w => h.1 ?_
      rw [e q hq, S1 q hq (mul_eq_zero_of_left w _), mul_zero]
    · obtain ⟨S', hS'⟩ := CoreArithmeticNs2740 (fun U t s ξ hξ => ((sh U _ (h2 U t s) ξ hξ).2.2 (pos _ (h1 _ (s.2.2 ξ hξ)).1)).1.differentiableAt.differentiableWithinAt)
        fun q hq => mul_pos (pos _ (h1 q hq).1) (norm_pos_iff.2 (u0 q hq))
      obtain ⟨f', g', matrixLinearDef_936, e', -⟩ := h4 S'
      refine ⟨f' * g * g₁, g' * f * g₁, mul_ne_zero (mul_ne_zero matrixLinearDef_936 linear_recurrence_eq_lem_96) g1, fun φ h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := h3 φ (right_ne_zero_of_mul (map_mul φ _ g₁ ▸ h))
      refine ⟨pos _ (h1 q hq).1, eq_div_of_mul_eq h ?_⟩
      simp only [map_mul, e q hq, e' q hq, hS' q hq]
      ring
  obtain ⟨f, linear_recurrence_eq_lem_96, h⟩ := (step 1 one_ne_zero).1
  exact (step f linear_recurrence_eq_lem_96).2 h

end ProjectiveVarieties
