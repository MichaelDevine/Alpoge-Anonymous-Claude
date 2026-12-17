import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv
import Proofs.Metric.ComplexDistFinset
import Proofs.Calculus.ComplexDerivDistEq3
import Proofs.Calculus.ComplexDerivDistLt
import Proofs.Metric.ComplexDistNorm

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.A.AuxNs1248

open Metric

theorem of_complex_dist_lem_11 {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (h_step_3633 ζ : ℂ)
    (aux_sym_3416 : Finset ℂ) (aux_sym_3679 : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < aux_sym_153 μ κ)
    (h_step_11842 : aux_sym_153 μ κ ≤ 1 / 16) (hr : 0 < r) (h_step_45546 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (h_step_10528 : ∀ a α, P a α → ∀ z ∈ ball h_step_3633 (aux_sym_153 μ κ * ρ), aux_sym_2685 μ κ ρ (fun z => c a z α) z)
    (aux_sym_6647 : ∀ a α, ¬ P a α → ∀ z ∈ ball h_step_3633 (3 * ρ), c a z α = 0)
    (h_step_1698 : ∀ a, ∃ α, P a α)
    (h_step_46335 : ∀ a α z, P a α → z ∈ ball h_step_3633 (aux_sym_153 μ κ * ρ) → c a z α = 0 → z ∈ aux_sym_3416)
    (h_step_48653 : ∀ u, ∀ z ∈ aux_sym_3416, ‖u - aux_sym_3679 u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball h_step_3633 (aux_sym_153 μ κ * ρ / 2) ∧ aux_sym_3679 u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < aux_sym_153 μ κ * ρ / 2) :
    AuxNs2555 c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have h_step_41279 := aux_lem_27493 μ
  have hσ2 := aux_le_lem_9744 μ
  set θ := aux_sym_153 μ κ with h_step_34178
  have aux_sym_1810 := aux_lem_31797 ι J c c U ζ h (sig μ) r η hh h_step_41279 hr hη.le ?_ ?_ ?_
  · refine of_complex_lem_774 c r η aux_sym_1810 le_rfl ?_
    have h_step_44950 : r * sig μ ≤ 1 := by nlinarith
    have h_step_10960 : 0 < r * sig μ := mul_pos hr h_step_41279
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ h_step_10960]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, h_step_13830, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, h_step_13830, aux_sym_8602, -, hd⟩ := hU u0 hu0
    have h_step_47735 : sig μ * h ≤ h := by nlinarith
    have h_step_6864 : ball u0 h ⊆ ball h_step_3633 (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 h_step_3633
      linarith
    have h_step_34046 : ball h_step_3633 (θ * ρ) ⊆ ball h_step_3633 (3 * ρ) := ball_subset_ball (by nlinarith)
    have h_step_31203 : u0 ∈ ball h_step_3633 (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have h_step_9781 : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have h_step_1294 := h_step_46335 a α z hP (h_step_6864 hz) h0
      have h1 := h_step_48653 u0 z h_step_1294
      rw [h_step_13830] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (h_step_10528 a α hP u0 h_step_31203).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact aux_sym_6647 a α hP z (h_step_34046 (h_step_6864 (ball_subset_ball h_step_47735 hz)))
    · obtain ⟨α, hP⟩ := h_step_1698 a
      exact fun h0 => h_step_9781 α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (aux_sym_7925 μ κ ρ (fun z => c a z α) u0 h hρ (h_step_10528 a α hP u0 h_step_31203) hh
          (by nlinarith) (h_step_9781 α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [aux_sym_6647 a α hP z (h_step_34046 (h_step_6864 (ball_subset_ball h_step_47735 hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end aux_sym_1422.A.AuxNs1248
