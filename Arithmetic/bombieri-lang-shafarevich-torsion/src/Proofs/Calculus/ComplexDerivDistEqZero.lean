import Mathlib
import Proofs.Calculus.ComplexDerivDist4
import Proofs.Convex.ConvexComplexDerivLe
import Proofs.Submodule.SubmoduleLinearMapRingHom
import Proofs.Polynomial.PolyComplexDerivEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs4696

open Complex Metric

theorem complex_dist_eq_zero_of_deriv_lem {N : ℕ} (g : Fin N → ℂ → ℂ) (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ (K : ℕ) (K0 : ℝ), 1 ≤ K0 ∧ ∀ c : Fin N → ℂ,
      ((∀ l ≤ K, aux_sym_1422.aux_sym_905 l (fun q => ∑ j, c j * g j q) 0 = 0) →
          ∀ q ∈ ball (0 : ℂ) 1, ∑ j, c j * g j q = 0) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ l ≤ K, ‖aux_sym_1422.aux_sym_905 l (fun q => ∑ j, c j * g j q) 0‖ ≤ M) →
        ∀ q : ℂ, ‖q‖ ≤ 1 / 4 →
          ‖(∑ j, c j * g j q) -
              ∑ k ∈ Finset.range (K + 1), aux_sym_1422.aux_sym_905 k (fun q => ∑ j, c j * g j q) 0 * q ^ k‖ ≤
            2 * (K0 * M) * (2 * ‖q‖) ^ (K + 1) := by
  obtain ⟨aux_sym_3731, h_step_15108, hA⟩ := aux_sym_1422.A.aux_lem_22564 N g (ball 0 1) {0} (1 / 2) isOpen_ball
    (isConnected_ball one_pos) hg isCompact_singleton (by norm_num) (by norm_num)
    (fun ζ hζ => by rw [Set.mem_singleton_iff.1 hζ]; exact ball_subset_ball (by norm_num))
  refine ⟨aux_sym_3731, max h_step_15108 1, le_max_right _ _, fun c => ⟨?_, ?_⟩⟩
  · intro h0 q hq
    by_contra aux_sym_8036
    obtain ⟨-, -, l, hl, aux_sym_8854, -⟩ := hA c ⟨q, hq, aux_sym_8036⟩ 0 rfl
    exact aux_sym_8854 (h0 l hl)
  · intro M hM h_step_36023 q hq
    set φ : ℂ → ℂ := fun q => ∑ j, c j * g j q with hφ
    have hdiff : DifferentiableOn ℂ φ (ball 0 1) := aux_sym_1422.A.SubmoduleLinearMapNs6.complex_deriv_lem_41 g _ hg c
    have hK1 : 0 ≤ max h_step_15108 1 := le_trans zero_le_one (le_max_right _ _)
    have aux_sym_7917 : ∀ t ∈ closedBall (0 : ℂ) (1 / 2), ‖φ t‖ ≤ max h_step_15108 1 * M := by
      intro t ht
      have aux_sym_8993 : t ∈ ball (0 : ℂ) 1 := closedBall_subset_ball (by norm_num) ht
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, φ u ≠ 0
      · obtain ⟨-, -, l, hl, -, hsup⟩ := hA c hz 0 rfl
        have h1 : (1 / 2 : ℝ) ^ l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h2 : 0 ≤ (1 / 2 : ℝ) ^ l := by positivity
        calc ‖φ t‖ ≤ h_step_15108 * ‖aux_sym_1422.aux_sym_905 l φ 0‖ * (1 / 2) ^ l := hsup t ht
          _ ≤ max h_step_15108 1 * M * 1 :=
            mul_le_mul (mul_le_mul (le_max_left _ _) (h_step_36023 l hl) (norm_nonneg _) hK1) h1 h2
              (mul_nonneg hK1 hM)
          _ = max h_step_15108 1 * M := mul_one _
      · push_neg at hz
        rw [hz t aux_sym_8993, norm_zero]
        exact mul_nonneg hK1 hM
    have hdc : DiffContOnCl ℂ φ (ball 0 (1 / 2)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball _ (by norm_num)]
      exact hdiff.mono (closedBall_subset_ball (by norm_num))
    have h := aux_sym_1422.A.aux_lem_18175 φ 0 (1 / 2) (max h_step_15108 1 * M) (by norm_num) hdc aux_sym_7917 (aux_sym_3731 + 1) q
      (by rw [sub_zero]; linarith)
    have e : ‖q - 0‖ / (1 / 2 : ℝ) = 2 * ‖q‖ := by rw [sub_zero]; ring
    simp only [sub_zero] at h
    rw [← e, sub_zero]
    exact h

end aux_sym_1422.A.AuxNs4696

namespace aux_sym_1422.A

open Complex Metric aux_sym_1422.A.AuxNs4696

theorem aux_lem_7633 : aux_sym_1422.A.complexDerivDistDef_10 := by
  intro N δ g hg
  obtain ⟨K, K0, hK0, hS⟩ := complex_dist_eq_zero_of_deriv_lem g hg
  refine ⟨K, (δ + 1) * (2 * K0 * 2 ^ (K + 1)), by positivity, fun w => ⟨?_, ?_⟩⟩
  · intro u hu
    set M := ‖complexDef_572 K g w‖ with hM
    have hhead : aux_decl_56 K g w u = ∑ i : Fin (δ + 1),
        u ^ (i : ℕ) * ∑ k ∈ Finset.range (K + 1), aux_sym_905 k (complexSumDef_53 g w i) 0 * aux_sym_2758 u ^ k := by
      simp only [aux_decl_56, complexSumDef_63, complexDef_572, complex_eq_lem_30]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Fin.sum_univ_eq_sum_range (fun k => aux_sym_905 k (complexSumDef_53 g w i) 0 * aux_sym_2758 u ^ k), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun k _ => by ring)
    have h_step_24246 : complexSumDef_57 g w u - aux_decl_56 K g w u = ∑ i : Fin (δ + 1), u ^ (i : ℕ) *
        (complexSumDef_53 g w i (aux_sym_2758 u) - ∑ k ∈ Finset.range (K + 1), aux_sym_905 k (complexSumDef_53 g w i) 0 * aux_sym_2758 u ^ k) := by
      rw [sum_eq_of_complex_lem_2, hhead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have hi : ∀ i : Fin (δ + 1), ‖u ^ (i : ℕ) *
        (complexSumDef_53 g w i (aux_sym_2758 u) - ∑ k ∈ Finset.range (K + 1), aux_sym_905 k (complexSumDef_53 g w i) 0 * aux_sym_2758 u ^ k)‖ ≤
        2 * K0 * 2 ^ (K + 1) * M * ‖aux_sym_2758 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
      intro i
      have hc : ∀ l ≤ K, ‖aux_sym_905 l (fun q => ∑ j, w i j * g j q) 0‖ ≤ M := by
        intro l hl
        have h1 : ‖complexDef_572 K g w ⟨l, by omega⟩ i‖ ≤ ‖complexDef_572 K g w ⟨l, by omega⟩‖ := norm_le_pi_norm _ i
        have h2 : ‖complexDef_572 K g w ⟨l, by omega⟩‖ ≤ M := norm_le_pi_norm _ _
        exact le_trans h1 h2
      have hr := (hS (w i)).2 M (norm_nonneg _) hc (aux_sym_2758 u) hu
      have hu1 : ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ δ := by
        calc ‖u‖ ^ (i : ℕ) ≤ (1 + ‖u‖) ^ (i : ℕ) := by gcongr; linarith
          _ ≤ (1 + ‖u‖) ^ δ := pow_le_pow_right₀ (by linarith [norm_nonneg u]) (by omega)
      rw [norm_mul, norm_pow]
      calc ‖u‖ ^ (i : ℕ) * ‖complexSumDef_53 g w i (aux_sym_2758 u) -
            ∑ k ∈ Finset.range (K + 1), aux_sym_905 k (complexSumDef_53 g w i) 0 * aux_sym_2758 u ^ k‖
          ≤ (1 + ‖u‖) ^ δ * (2 * (K0 * M) * (2 * ‖aux_sym_2758 u‖) ^ (K + 1)) :=
            mul_le_mul hu1 hr (norm_nonneg _) (by positivity)
        _ = 2 * K0 * 2 ^ (K + 1) * M * ‖aux_sym_2758 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by ring
    rw [h_step_24246]
    calc ‖∑ i : Fin (δ + 1), u ^ (i : ℕ) *
          (complexSumDef_53 g w i (aux_sym_2758 u) - ∑ k ∈ Finset.range (K + 1), aux_sym_905 k (complexSumDef_53 g w i) 0 * aux_sym_2758 u ^ k)‖
        ≤ ∑ i : Fin (δ + 1), 2 * K0 * 2 ^ (K + 1) * M * ‖aux_sym_2758 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ :=
          le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i _ => hi i))
      _ = (δ + 1) * (2 * K0 * 2 ^ (K + 1)) * M * ‖aux_sym_2758 u‖ ^ (K + 1) * (1 + ‖u‖) ^ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  · rintro ⟨u, hu, hfu⟩ he
    apply hfu
    rw [sum_eq_of_complex_lem_2]
    refine Finset.sum_eq_zero (fun i _ => ?_)
    have h0 : ∀ l ≤ K, aux_sym_905 l (fun q => ∑ j, w i j * g j q) 0 = 0 := by
      intro l hl
      exact congrFun (congrFun he ⟨l, by omega⟩) i
    have := (hS (w i)).1 h0 (aux_sym_2758 u) (complex_dist_mem_lem_9 hu)
    simp only [complexSumDef_53]
    rw [this, mul_zero]

end aux_sym_1422.A
