import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff
import Proofs.CoreArithmetic.CombinatoricsGraphNs164CoreArithmeticCard
import Proofs.CombinatoricsGraph.CoreArithmeticNs2040CombinatoricsGraphLt
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs164NormLtAbs
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs164CombinatoricsGraph228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.A.CombinatoricsGraphNs164

open Metric

theorem core_arithmetic_prop_lem_3460 {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (h_step_hyp_4124 ζ : ℂ)
    (IsDedekindZetaDiffOnDiffExistsPred : Finset ℂ) (sum_ne_zero_of_abs_lem : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < matrixLinearDef_20 μ κ)
    (h_step_hyp_13438 : matrixLinearDef_20 μ κ ≤ 1 / 16) (hr : 0 < r) (h_step_hyp_51420 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (h_mem_hyp_856 : ∀ a α, P a α → ∀ z ∈ ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ), IsDiffOnDiffNormExistsPred μ κ ρ (fun z => c a z α) z)
    (witt_subspace_eq_zero_lem_174 : ∀ a α, ¬ P a α → ∀ z ∈ ball h_step_hyp_4124 (3 * ρ), c a z α = 0)
    (h_exists_hyp_2 : ∀ a, ∃ α, P a α)
    (h_mem_hyp_3606 : ∀ a α z, P a α → z ∈ ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ) → c a z α = 0 → z ∈ IsDedekindZetaDiffOnDiffExistsPred)
    (h_norm_le_hyp_144 : ∀ u, ∀ z ∈ IsDedekindZetaDiffOnDiffExistsPred, ‖u - sum_ne_zero_of_abs_lem u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball h_step_hyp_4124 (matrixLinearDef_20 μ κ * ρ / 2) ∧ sum_ne_zero_of_abs_lem u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < matrixLinearDef_20 μ κ * ρ / 2) :
    CoreArithmeticNs1474 c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have h_le_hyp_11494 := combinatorics_graph_le_lem_2554 μ
  have hσ2 := combinatorics_graph_le_lem_2868 μ
  set θ := matrixLinearDef_20 μ κ with h_step_hyp_38700
  have val_fld_918 := matrix_linear_eq_lem_13370 ι J c c U ζ h (sig μ) r η hh h_le_hyp_11494 hr hη.le ?_ ?_ ?_
  · refine core_arithmetic_prop_lem_3172 c r η val_fld_918 le_rfl ?_
    have h_le_hyp_12526 : r * sig μ ≤ 1 := by nlinarith
    have h_lt_hyp_430 : 0 < r * sig μ := mul_pos hr h_le_hyp_11494
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ h_lt_hyp_430]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, h_eq_hyp_2426, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, h_eq_hyp_2426, infPlaceFinPlaceDiscrDef, -, hd⟩ := hU u0 hu0
    have h_le_hyp_13238 : sig μ * h ≤ h := by nlinarith
    have h_subset_hyp_38 : ball u0 h ⊆ ball h_step_hyp_4124 (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 h_step_hyp_4124
      linarith
    have h_step_hyp_38568 : ball h_step_hyp_4124 (θ * ρ) ⊆ ball h_step_hyp_4124 (3 * ρ) := ball_subset_ball (by nlinarith)
    have h_mem_hyp_2410 : u0 ∈ ball h_step_hyp_4124 (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have h_ne_zero_hyp_320 : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have h_eq_hyp_194 := h_mem_hyp_3606 a α z hP (h_subset_hyp_38 hz) h0
      have h1 := h_norm_le_hyp_144 u0 z h_eq_hyp_194
      rw [h_eq_hyp_2426] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (h_mem_hyp_856 a α hP u0 h_mem_hyp_2410).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact witt_subspace_eq_zero_lem_174 a α hP z (h_step_hyp_38568 (h_subset_hyp_38 (ball_subset_ball h_le_hyp_13238 hz)))
    · obtain ⟨α, hP⟩ := h_exists_hyp_2 a
      exact fun h0 => h_ne_zero_hyp_320 α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (convex_measure_eq_zero_lem_822 μ κ ρ (fun z => c a z α) u0 h hρ (h_mem_hyp_856 a α hP u0 h_mem_hyp_2410) hh
          (by nlinarith) (h_ne_zero_hyp_320 α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [witt_subspace_eq_zero_lem_174 a α hP z (h_step_hyp_38568 (h_subset_hyp_38 (ball_subset_ball h_le_hyp_13238 hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end PolynomialRingsNs360.A.CombinatoricsGraphNs164
