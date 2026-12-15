import Mathlib
import Proofs.CoreArithmetic.ACoreArithmeticLe
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228
import Proofs.MatrixLinear.MatrixLinearNs778SchemesCurvesNs4
import Proofs.CoreArithmetic.CombinatoricsGraphNs744TensorLiouvilleEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs744

open Complex Metric

theorem norm_sum_le_of_diff_on_diff_lem_2 {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, PolynomialRingsNs360.artinGaloisDef_152 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖PolynomialRingsNs360.artinGaloisDef_152 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), PolynomialRingsNs360.artinGaloisDef_152 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨core_arithmetic_ne_zero_lem_264, h_ne_zero_hyp_520, hA⟩ := PolynomialRingsNs360.A.matrix_linear_subset_lem_72 N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨core_arithmetic_ne_zero_lem_264, max h_ne_zero_hyp_520 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨-, -, l, hl, matrix_linear_ne_zero_lem_686, -⟩ := hA c ⟨q, hq, coeff_ne_zero_of_val_lem⟩ 0 rfl
    exact matrix_linear_ne_zero_lem_686 (h0 l hl)
  · intro M hM h_step_hyp_40776 q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := PolynomialRingsNs360.A.MatrixLinearNs778.diff_on_diff_sum_eq_lem g _ hg c
    have hK1 : 0 ≤ max h_ne_zero_hyp_520 1 := le_trans zero_le_one (le_max_right _ _)
    have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max h_ne_zero_hyp_520 1 * M := by
      intro t ht
      have val_prod_le_lem_4 : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ h_ne_zero_hyp_520 * ‖PolynomialRingsNs360.artinGaloisDef_152 l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max h_ne_zero_hyp_520 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (h_step_hyp_40776 l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max h_ne_zero_hyp_520 1 * M := mul_one _
      · push_neg at hz
        rw [hz t val_prod_le_lem_4, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := PolynomialRingsNs360.A.complex_analytic_eq_lem_552 φ 0 (1 / 2) (max h_ne_zero_hyp_520 1 * M) (by norm_num) hdc supp_coeff_le_of_mvpoly_poly_lem_80 (core_arithmetic_ne_zero_lem_264 + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end PolynomialRingsNs360.A.CombinatoricsGraphNs744

namespace PolynomialRingsNs360.A

open Complex Metric PolynomialRingsNs360.A.CombinatoricsGraphNs744

theorem combinatorics_graph_eq_lem_1316 : PolynomialRingsNs360.A.IsDiffOnDiffNormExistsPred6 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := norm_sum_le_of_diff_on_diff_lem_2 g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖coreArithmeticDef_2576 K g w‖ with hM
    have hhead : coreArithmeticDef_16 K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), artinGaloisDef_152 k (coreArithmeticDef_2214 g w i) 0 * complexAnalyticDef_42 u ^ k := by
      simp only [coreArithmeticDef_16, sumDef_556, coreArithmeticDef_2576, core_arithmetic_eq_lem_900]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => artinGaloisDef_152 k (coreArithmeticDef_2214 g w i) 0 * complexAnalyticDef_42 u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have h_step_hyp_27416 : sumDef_542 g w u - coreArithmeticDef_16 K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (coreArithmeticDef_2214 g w i (complexAnalyticDef_42 u) - ∑ k ∈ Finset.range (K + 1), artinGaloisDef_152 k (coreArithmeticDef_2214 g w i) 0 * complexAnalyticDef_42 u ^ k) := by
      rw [core_arithmetic_prop_of_sum_lem_6, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (coreArithmeticDef_2214 g w i (complexAnalyticDef_42 u) - ∑ k ∈ Finset.range (K + 1), artinGaloisDef_152 k (coreArithmeticDef_2214 g w i) 0 * complexAnalyticDef_42 u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖complexAnalyticDef_42 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖artinGaloisDef_152 l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖coreArithmeticDef_2576 K g w ⟨l, by omega⟩ i‖ ≤ ‖coreArithmeticDef_2576 K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖coreArithmeticDef_2576 K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (complexAnalyticDef_42 u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖coreArithmeticDef_2214 g w i (complexAnalyticDef_42 u) -
            ∑ k ∈ Finset.range (K + 1), artinGaloisDef_152 k (coreArithmeticDef_2214 g w i) 0 * complexAnalyticDef_42 u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖complexAnalyticDef_42 u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖complexAnalyticDef_42 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [h_step_hyp_27416]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (coreArithmeticDef_2214 g w i (complexAnalyticDef_42 u) - ∑ k ∈ Finset.range (K + 1), artinGaloisDef_152 k (coreArithmeticDef_2214 g w i) 0 * complexAnalyticDef_42 u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖complexAnalyticDef_42 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖complexAnalyticDef_42 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [core_arithmetic_prop_of_sum_lem_6]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, artinGaloisDef_152 l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (complexAnalyticDef_42 u) (core_arithmetic_lt_lem_606 hu)
    simp only [coreArithmeticDef_2214]
    rw [this, mul_zero]

end PolynomialRingsNs360.A
