import Proofs.Convex.ConvexMeasureMvpolyEq
import Proofs.Measure.MeasureMvpolyPoly12

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs4272

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem mvpoly_complex_ne_zero_lem_10 (sh : mvpolyComplexDerivDef_4) (li : Liouville) (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.AuxNs3221 f) :
    ∃ (Q : MvPolynomial (Fin n) ℂ) (a : ℕ), ∃ C > (0 : ℝ),
      (∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (∀ x ∈ U.aux_sym_124 ξ, f x ≠ 0) → MvPolynomial.eval ξ Q ≠ 0) ∧
      ∀ x ∈ U.Ω, aux_sym_177 U.Δ (U.p x) ^ a * ‖MvPolynomial.eval (U.p x) Q‖ ≤ C * ‖f x‖ := by
  obtain ⟨aux_sym_5811, a, C₀, hC₀⟩ := hf
  set m := a * (U.Δ.totalDegree + 1)
  set F : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ a * f x with hF
  have hC : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
  set C := max C₀ 1
  have h_step_25088 : ∀ x ∈ U.Ω, ‖F x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ m := fun x hx => by
    rw [hF, norm_mul, norm_pow]
    exact (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos (lt_of_complex_lem_25 _) _).le)
  obtain ⟨Q, hQ⟩ := mvpoly_complex_ne_zero_of_norm_lem sh li hU (aux_sym_8660 (aux_lem_31749 (eval_of_mvpoly_complex_lem_15 U.Δ) a) aux_sym_5811) h_step_25088
  obtain ⟨C', hC', hΔ⟩ := norm_eval_le_of_complex_lem U.Δ
  obtain ⟨K, hK, h_step_10229⟩ := aux_le_lem_1830 U.Δ
  refine ⟨Q, m * U.aux_sym_377 + U.Δ.totalDegree * a, K ^ (m * U.aux_sym_377 + U.Δ.totalDegree * a) * (C ^ U.aux_sym_377 * C' ^ a),
    by positivity, fun ξ hξ aux_sym_8036 => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hb⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
    have hbij := hb ξ (mem_ball_self hr)
    rw [← hQ ξ hξ, prod_eq_lem_154 hbij]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    have hi := hbij.mapsTo (mem_univ i)
    exact mul_ne_zero (pow_ne_zero _ (hU.2.1 _ hi.1)) (aux_sym_8036 _ hi)
  · have hξ := hU.2.1 x hx
    obtain ⟨r, hr, σ, -, -, hb⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hξ
    have hbij := hb _ (mem_ball_self hr)
    obtain ⟨j, -, hj⟩ := hbij.surjOn (show x ∈ U.aux_sym_124 (U.p x) from ⟨hx, rfl⟩)
    set T := 1 + aux_sym_1914 (U.p x)
    have hT : 1 ≤ T := aux_le_lem_1620 _
    have hB : 1 ≤ C * T ^ m := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT)
    have h_step_12352 : ∏ i ∈ Finset.univ.erase j, ‖F (σ i (U.p x))‖ ≤ (C * T ^ m) ^ U.aux_sym_377 := by
      refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (g := fun _ => C * T ^ m) fun i _ => ?_).trans ?_
      · have hi := hbij.mapsTo (mem_univ i)
        have := h_step_25088 _ hi.1
        rwa [show U.p (σ i (U.p x)) = U.p x from hi.2] at this
      · rw [Finset.prod_const]
        exact pow_le_pow_right₀ hB ((Finset.card_le_univ _).trans (Fintype.card_fin _).le)
    have h_step_12739 : ‖MvPolynomial.eval (U.p x) Q‖ ≤ (C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.aux_sym_377 := by
      rw [← hQ _ hξ, prod_eq_lem_154 hbij, norm_prod,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), show σ j (U.p x) = x from hj]
      refine mul_le_mul ?_ h_step_12352 (Finset.prod_nonneg fun i _ => norm_nonneg _) (by positivity)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hΔ _) _) (norm_nonneg _)
    have hρ := aux_le_lem_6781 U.Δ (U.p x)
    calc aux_sym_177 U.Δ (U.p x) ^ (m * U.aux_sym_377 + U.Δ.totalDegree * a) * ‖MvPolynomial.eval (U.p x) Q‖
        ≤ aux_sym_177 U.Δ (U.p x) ^ (m * U.aux_sym_377 + U.Δ.totalDegree * a) *
          ((C' * T ^ U.Δ.totalDegree) ^ a * ‖f x‖ * (C * T ^ m) ^ U.aux_sym_377) :=
          mul_le_mul_of_nonneg_left h_step_12739 (pow_nonneg hρ _)
      _ = (aux_sym_177 U.Δ (U.p x) * T) ^ (m * U.aux_sym_377 + U.Δ.totalDegree * a) * (C ^ U.aux_sym_377 * C' ^ a * ‖f x‖) := by
          simp only [mul_pow, pow_add, pow_mul]; ring
      _ ≤ K ^ (m * U.aux_sym_377 + U.Δ.totalDegree * a) * (C ^ U.aux_sym_377 * C' ^ a * ‖f x‖) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h_step_10229 _) _) (by positivity)
      _ = _ := by ring

end AuxNs4272

end aux_sym_5167.aux_sym_7962.AuxNs362
