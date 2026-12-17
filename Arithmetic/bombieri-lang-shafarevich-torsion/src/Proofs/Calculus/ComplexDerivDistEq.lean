import Mathlib
import Proofs.Calculus.LinIndepComplexDeriv
import Proofs.Convex.ConvexComplexDerivLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace aux_sym_1422.A.AuxNs3498

theorem complex_deriv_eq_of_finset_lem (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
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

theorem aux_eq_lem_6279 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : aux_sym_153 μ κ * (16 * κ * 8 ^ (μ + 1)) = 1 := by
  unfold aux_sym_153
  exact one_div_mul_cancel (by positivity)

theorem aux_le_lem_6713 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 16 ≤ 16 * κ * 8 ^ (μ + 1) := by
  have h_step_21241 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  nlinarith

end aux_sym_1422.A.AuxNs3498

namespace aux_sym_1422.A

open aux_sym_1422.A.AuxNs3498

theorem aux_lem_7757 (h0 : complexDistNormDef_10) : aux_sym_8971 := by
  intro μ κ ρ f ζ hρ aux_sym_812
  obtain ⟨hκ, hdiff, l, hl, aux_sym_8854, aux_sym_7917⟩ := aux_sym_812
  set θ := aux_sym_153 μ κ with h_step_34178
  have hθ : 0 < θ := aux_lt_lem_492 μ κ hκ
  have h_step_11842 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := aux_eq_lem_6279 μ κ hκ
  have hX := aux_le_lem_6713 μ κ hκ
  have h_step_30164 : θ ≤ 1 / 16 := by nlinarith
  by_contra hcon
  have h1 : ((μ : ℕ∞) + 1) ≤ {z | z ∈ ball ζ (θ * ρ) ∧ f z = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge hcon)
  obtain ⟨T, h_step_50408, hTcard⟩ := Set.exists_subset_encard_eq h1
  have h_step_27827 : T.encard = ((μ + 1 : ℕ) : ℕ∞) := by rw [hTcard]; push_cast; rfl
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe h_step_27827).exists_finset_coe
  have h_step_9216 : F.card = μ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at h_step_27827
    exact_mod_cast h_step_27827
  have h_step_10735 : ∀ z ∈ F, ‖z - ζ‖ < θ * ρ ∧ f z = 0 := fun z hz => by
    have h := h_step_50408 (Finset.mem_coe.mpr hz)
    exact ⟨by simpa [mem_ball, dist_eq_norm] using h.1, h.2⟩
  obtain ⟨g, hg, hfg⟩ := complex_deriv_eq_of_finset_lem f (ball ζ (2 * ρ)) isOpen_ball hdiff F (fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm]; nlinarith [(h_step_10735 z hz).1], (h_step_10735 z hz).2⟩)
  set M := κ * ‖aux_sym_905 l f ζ‖ * ρ ^ l with hM
  have h_step_18911 : 0 < (ρ / 2) ^ (μ + 1) := by positivity
  have h_step_46513 : ∀ t ∈ sphere ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    rw [mem_sphere, dist_eq_norm] at ht
    have aux_sym_8200 : (ρ / 2) ^ (μ + 1) ≤ ‖∏ z ∈ F, (t - z)‖ := by
      rw [norm_prod, ← h_step_9216, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have hz' := (h_step_10735 z hz).1
      have h3 := norm_sub_norm_le (t - ζ) (z - ζ)
      rw [sub_sub_sub_cancel_right] at h3
      nlinarith
    have hft : ‖f t‖ ≤ M := aux_sym_7917 t (by rw [mem_closedBall, dist_eq_norm]; exact ht.le)
    rw [hfg t, norm_mul] at hft
    rw [le_div_iff₀ h_step_18911]
    nlinarith [norm_nonneg (g t)]
  have aux_sym_7472 : ∀ t ∈ closedBall ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) ?_ ?_
    · rw [frontier_ball _ hρ.ne']
      exact h_step_46513
    · rw [closure_ball _ hρ.ne']
      exact ht
  have h_step_41736 : ∀ t ∈ closedBall ζ (θ * ρ), ‖f t‖ ≤ (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have aux_sym_8200 : ‖∏ z ∈ F, (t - z)‖ ≤ (2 * θ * ρ) ^ (μ + 1) := by
      rw [norm_prod, ← h_step_9216, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro z hz
      have hz' := (h_step_10735 z hz).1
      have h3 := norm_sub_le_norm_sub_add_norm_sub t ζ z
      rw [norm_sub_rev ζ z] at h3
      linarith
    rw [hfg t, norm_mul]
    exact mul_le_mul aux_sym_8200 (aux_sym_7472 t (by rw [mem_closedBall, dist_eq_norm]; nlinarith))
      (norm_nonneg _) (by positivity)
  have h_step_170 : 0 < θ * ρ := mul_pos hθ hρ
  have key := h0 f ζ (θ * ρ) _ h_step_170
    (hdiff.diffContOnCl_ball (closedBall_subset_ball (by nlinarith))) h_step_41736 l
  have he : (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) =
      (4 * θ) ^ (μ + 1) * κ * (‖aux_sym_905 l f ζ‖ * ρ ^ l) := by
    rw [hM, mul_div_assoc', ← div_mul_eq_mul_div, ← div_pow]
    have : 2 * θ * ρ / (ρ / 2) = 4 * θ := by field_simp; ring
    rw [this]
    ring
  rw [he, mul_pow] at key
  have hA : 0 < ‖aux_sym_905 l f ζ‖ * ρ ^ l := mul_pos (norm_pos_iff.mpr aux_sym_8854) (by positivity)
  have aux_sym_4295 : θ ^ l ≤ (4 * θ) ^ (μ + 1) * κ := by
    have : θ ^ l * (‖aux_sym_905 l f ζ‖ * ρ ^ l) ≤ ((4 * θ) ^ (μ + 1) * κ) * (‖aux_sym_905 l f ζ‖ * ρ ^ l) := by
      nlinarith
    exact le_of_mul_le_mul_right this hA
  have aux_sym_5406 : θ ^ (μ + 1) ≤ θ ^ (l + 1) :=
    pow_le_pow_of_le_one hθ.le (by linarith) (by omega)
  have h_step_17377 : (4 : ℝ) ^ (μ + 1) ≤ 8 ^ (μ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h_step_32036 : 0 < θ ^ l := pow_pos hθ l
  have h_step_3251 : θ ^ l ≤ (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by
    rw [mul_pow] at aux_sym_4295
    have h_step_18868 : 0 ≤ κ := by linarith
    calc θ ^ l ≤ 4 ^ (μ + 1) * θ ^ (μ + 1) * κ := aux_sym_4295
      _ ≤ 8 ^ (μ + 1) * θ ^ (l + 1) * κ := by gcongr
      _ = (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by ring
  have h_step_17156 : (8 : ℝ) ^ (μ + 1) * κ * θ = 1 / 16 := by linear_combination h_step_11842 / 16
  rw [h_step_17156] at h_step_3251
  linarith

theorem aux_lem_3222 : aux_sym_8971 := aux_lem_7757 aux_lem_941

end aux_sym_1422.A
