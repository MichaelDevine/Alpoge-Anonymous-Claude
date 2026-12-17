import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivFilterEqZero3

namespace AuxNs288
namespace Core
namespace AuxNs282

open Complex Filter Topology Metric

theorem deriv_norm_le_of_complex_lem_7 (g : ℂ → ℂ) (c : ℂ) (R B : ℝ) (hR : 0 < R) (hB : 0 < B)
    (hg : DifferentiableOn ℂ g (ball c (4 * R))) (aux_sym_8036 : ∀ z ∈ ball c (4 * R), g z ≠ 0)
    (aux_sym_7917 : ∀ z ∈ ball c (4 * R), Real.log ‖g z‖ - Real.log ‖g c‖ ≤ B) :
    ‖deriv (logDeriv g) c‖ ≤ 4 * B / R ^ 2 := by
  obtain ⟨h, hh, h0, aux_sym_4200, aux_sym_2511⟩ := complex_deriv_eq_zero_lem_13 g c (4 * R) (by positivity) hg aux_sym_8036
  have hc : c ∈ ball c (4 * R) := mem_ball_self (by positivity)
  have aux_sym_8919 : ∀ z ∈ ball c (4 * R), (h z).re ≤ B := by
    intro z hz
    have hn := congrArg (fun w : ℂ => ‖w‖) (aux_sym_4200 z hz)
    simp only [Complex.norm_exp, norm_div] at hn
    have aux_sym_5417 : (h z).re = Real.log (‖g z‖ / ‖g c‖) := by rw [← hn, Real.log_exp]
    rw [aux_sym_5417, Real.log_div (norm_ne_zero_iff.mpr (aux_sym_8036 z hz)) (norm_ne_zero_iff.mpr (aux_sym_8036 c hc))]
    exact aux_sym_7917 z hz
  have hmaps : ∀ w ∈ ball (0 : ℂ) (4 * R), c + w ∈ ball c (4 * R) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hw
  have hf : DifferentiableOn ℂ (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) := by
    refine hh.comp ?_ hmaps
    exact ((differentiable_const c).add differentiable_id).differentiableOn
  have hf₁ : Set.MapsTo (fun w => h (c + w)) (ball (0 : ℂ) (4 * R)) {z | z.re ≤ B} := by
    intro w hw
    exact aux_sym_8919 _ (hmaps w hw)
  have h_step_46513 : ∀ z ∈ sphere c R, ‖h z‖ ≤ 2 * B := by
    intro z hz
    have h_step_45960 : ‖z - c‖ = R := mem_sphere_iff_norm.mp hz
    have hw : z - c ∈ ball (0 : ℂ) (4 * R) := by
      rw [mem_ball_zero_iff, h_step_45960]; linarith
    have hbc := Complex.borelCaratheodory_zero (f := fun w => h (c + w)) hB hf hf₁
      (by positivity) hw (by simpa using h0)
    simp only [add_sub_cancel, h_step_45960] at hbc
    have h3 : 2 * B * R / (4 * R - R) = 2 * B / 3 := by
      field_simp; ring
    rw [h3] at hbc
    linarith
  have aux_sym_446 : DiffContOnCl ℂ h (ball c R) :=
    hh.diffContOnCl_ball (closedBall_subset_ball (by linarith))
  have h_step_50291 := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR aux_sym_446 h_step_46513
  have aux_sym_6565 : iteratedDeriv 2 h c = deriv (deriv h) c := by
    rw [iteratedDeriv_eq_iterate]; rfl
  have aux_sym_398 : deriv h =ᶠ[𝓝 c] logDeriv g :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hc) aux_sym_2511
  rw [aux_sym_6565, aux_sym_398.deriv_eq] at h_step_50291
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) * (2 * B) / R ^ 2 = 4 * B / R ^ 2 := by
    norm_num [Nat.factorial]; ring
  rw [hfac] at h_step_50291
  exact h_step_50291

end AuxNs282
end Core
end AuxNs288
