import Mathlib
import Proofs.MatrixLinear.ADiffOnDiff
import Proofs.ComplexAnalytic.ComplexAnalyticNs116NormLe228

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace PolynomialRingsNs360.A.CoreArithmeticNs2040

theorem diff_on_diff_prod_mem_lem (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ U ∧ f z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ t, f t = (∏ z ∈ F, (t - z)) * g t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨f, hf, fun t => by simp⟩
  | insert a F ha ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hF z (Finset.mem_insert_of_mem hz))
    have haF := hF a (Finset.mem_insert_self a F)
    have hga : g a = 0 := by
      have h1 := hfg a
      rw [haF.2] at h1
      have hp : (∏ z ∈ F, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        rw [sub_eq_zero] at h
        subst h
        exact ha hz
      exact (mul_eq_zero.mp h1.symm).resolve_left hp
    refine ⟨dslope g a, (Complex.differentiableOn_dslope (hU.mem_nhds haF.1)).mpr hg, fun t => ?_⟩
    have h2 := sub_smul_dslope g a t
    rw [hga, sub_zero, smul_eq_mul] at h2
    rw [hfg t, Finset.prod_insert ha, ← h2]
    ring

theorem core_arithmetic_le_lem_2624 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : matrixLinearDef_20 μ κ * (16 * κ * 8 ^ (μ + 1)) = 1 := by
  unfold matrixLinearDef_20
  exact one_div_mul_cancel (by positivity)

theorem core_arithmetic_le_lem_4334 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 16 ≤ 16 * κ * 8 ^ (μ + 1) := by
  have h_dvd_hyp_98 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  nlinarith

end PolynomialRingsNs360.A.CoreArithmeticNs2040

namespace PolynomialRingsNs360.A

open PolynomialRingsNs360.A.CoreArithmeticNs2040

theorem core_arithmetic_eq_lem_5998 (h0 : IsNormLePred42) : MatrixLinearNs2338 := by
  intro μ κ ρ f ζ hρ val_fld_256
  obtain ⟨hκ, hdiff, l, hl, matrix_linear_ne_zero_lem_686, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := val_fld_256
  set θ := matrixLinearDef_20 μ κ with h_step_hyp_38700
  have hθ : 0 < θ := matrix_linear_lt_lem_164 μ κ hκ
  have h_step_hyp_13438 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := core_arithmetic_le_lem_2624 μ κ hκ
  have hX := core_arithmetic_le_lem_4334 μ κ hκ
  have h_step_hyp_34214 : θ ≤ 1 / 16 := by nlinarith
  by_contra hcon
  have h1 : ((μ : ℕ∞) + 1) ≤ {z | z ∈ ball ζ (θ * ρ) ∧ f z = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge hcon)
  obtain ⟨T, h_ideal_mem_hyp_60, hTcard⟩ := Set.exists_subset_encard_eq h1
  have h_ncard_hyp_2 : T.encard = ((μ + 1 : ℕ) : ℕ∞) := by rw [hTcard]; push_cast; rfl
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe h_ncard_hyp_2).exists_finset_coe
  have h_card_le_hyp_56 : F.card = μ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at h_ncard_hyp_2
    exact_mod_cast h_ncard_hyp_2
  have h_step_hyp_12176 : ∀ z ∈ F, ‖z - ζ‖ < θ * ρ ∧ f z = 0 := fun z hz => by
    have h := h_ideal_mem_hyp_60 (Finset.mem_coe.mpr hz)
    exact ⟨by simpa [mem_ball, dist_eq_norm] using h.1, h.2⟩
  obtain ⟨g, hg, hfg⟩ := diff_on_diff_prod_mem_lem f (ball ζ (2 * ρ)) isOpen_ball hdiff F (fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm]; nlinarith [(h_step_hyp_12176 z hz).1], (h_step_hyp_12176 z hz).2⟩)
  set M := κ * ‖artinGaloisDef_152 l f ζ‖ * ρ ^ l with hM
  have h_le_hyp_5268 : 0 < (ρ / 2) ^ (μ + 1) := by positivity
  have h_step_hyp_52550 : ∀ t ∈ sphere ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    rw [mem_sphere, dist_eq_norm] at ht
    have mvpoly_poly_tot_deg_le_lem_206 : (ρ / 2) ^ (μ + 1) ≤ ‖∏ z ∈ F, (t - z)‖ := by
      rw [norm_prod, ← h_card_le_hyp_56, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have hz' := (h_step_hyp_12176 z hz).1
      have h3 := norm_sub_norm_le (t - ζ) (z - ζ)
      rw [sub_sub_sub_cancel_right] at h3
      nlinarith
    have hft : ‖f t‖ ≤ M := supp_coeff_le_of_mvpoly_poly_lem_80 t (by rw [mem_closedBall, dist_eq_norm]; exact ht.le)
    rw [hfg t, norm_mul] at hft
    rw [le_div_iff₀ h_le_hyp_5268]
    nlinarith [norm_nonneg (g t)]
  have core_arithmetic_prop_lem_2620 : ∀ t ∈ closedBall ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) ?_ ?_
    · rw [frontier_ball _ hρ.ne']
      exact h_step_hyp_52550
    · rw [closure_ball _ hρ.ne']
      exact ht
  have h_step_hyp_47216 : ∀ t ∈ closedBall ζ (θ * ρ), ‖f t‖ ≤ (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have mvpoly_poly_tot_deg_le_lem_206 : ‖∏ z ∈ F, (t - z)‖ ≤ (2 * θ * ρ) ^ (μ + 1) := by
      rw [norm_prod, ← h_card_le_hyp_56, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro z hz
      have hz' := (h_step_hyp_12176 z hz).1
      have h3 := norm_sub_le_norm_sub_add_norm_sub t ζ z
      rw [norm_sub_rev ζ z] at h3
      linarith
    rw [hfg t, norm_mul]
    exact mul_le_mul mvpoly_poly_tot_deg_le_lem_206 (core_arithmetic_prop_lem_2620 t (by rw [mem_closedBall, dist_eq_norm]; nlinarith))
      (norm_nonneg _) (by positivity)
  have h_lt_hyp_2 : 0 < θ * ρ := mul_pos hθ hρ
  have key := h0 f ζ (θ * ρ) _ h_lt_hyp_2
    (hdiff.diffContOnCl_ball (closedBall_subset_ball (by nlinarith))) h_step_hyp_47216 l
  have he : (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) =
      (4 * θ) ^ (μ + 1) * κ * (‖artinGaloisDef_152 l f ζ‖ * ρ ^ l) := by
    rw [hM, mul_div_assoc', ← div_mul_eq_mul_div, ← div_pow]
    have : 2 * θ * ρ / (ρ / 2) = 4 * θ := by field_simp; ring
    rw [this]
    ring
  rw [he, mul_pow] at key
  have hA : 0 < ‖artinGaloisDef_152 l f ζ‖ * ρ ^ l := mul_pos (norm_pos_iff.mpr matrix_linear_ne_zero_lem_686) (by positivity)
  have core_arithmetic_eq_of_matrix_lem_356 : θ ^ l ≤ (4 * θ) ^ (μ + 1) * κ := by
    have : θ ^ l * (‖artinGaloisDef_152 l f ζ‖ * ρ ^ l) ≤ ((4 * θ) ^ (μ + 1) * κ) * (‖artinGaloisDef_152 l f ζ‖ * ρ ^ l) := by
      nlinarith
    exact le_of_mul_le_mul_right this hA
  have deriv_coeff_nat_deg_le_lem_6 : θ ^ (μ + 1) ≤ θ ^ (l + 1) :=
    pow_le_pow_of_le_one hθ.le (by linarith) (by omega)
  have h_le_hyp_4810 : (4 : ℝ) ^ (μ + 1) ≤ 8 ^ (μ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h_eq_hyp_5564 : 0 < θ ^ l := pow_pos hθ l
  have h_le_hyp_918 : θ ^ l ≤ (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by
    rw [mul_pow] at core_arithmetic_eq_of_matrix_lem_356
    have h_le_hyp_5262 : 0 ≤ κ := by linarith
    calc θ ^ l ≤ 4 ^ (μ + 1) * θ ^ (μ + 1) * κ := core_arithmetic_eq_of_matrix_lem_356
      _ ≤ 8 ^ (μ + 1) * θ ^ (l + 1) * κ := by gcongr
      _ = (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by ring
  have h_norm_lt_hyp_22 : (8 : ℝ) ^ (μ + 1) * κ * θ = 1 / 16 := by linear_combination h_step_hyp_13438 / 16
  rw [h_norm_lt_hyp_22] at h_le_hyp_918
  linarith

theorem matrix_linear_eq_lem_1338 : MatrixLinearNs2338 := core_arithmetic_eq_lem_5998 complex_analytic_eq_lem_20

end PolynomialRingsNs360.A
