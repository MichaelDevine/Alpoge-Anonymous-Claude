import Proofs.ConvexMeasure.MatrixLinearNs116CoreArithmeticEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs2664

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n}

private theorem polynomial_rings_eq_lem_3602 (ξ : Space2 n) {r : ℝ} (hr : 0 < r) :
    volume (ball ξ r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n) := by
  rw [volume_pi_ball ξ hr]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm,
    ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem exp_norm_exists_lem_10 (combinatoricsGraphDef_234 : CoreArithmeticStruct526) {φ : X → ℝ} {f : X → ℂ} (hf : f ∈ U.matrix_linear_eventually_lem_2 φ) (M : ℝ) : ∃ C ≥ (0 : ℝ),
    ∀ ξ r σ, 0 < r → U.IsDiffOnDiffMemPred (ball ξ r) σ → (∀ ζ ∈ ball ξ r, φ (σ ζ) ≤ φ (σ ξ) + M) →
      ‖f (σ ξ)‖ ^ 2 * r ^ (2 * n) ≤ C * Real.exp (φ (σ ξ)) := by
  obtain ⟨hh, -, hm⟩ := hf
  set m := U.mass_2 fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))
  refine ⟨Real.exp M * m.toReal / Real.pi ^ n, by positivity, fun ξ r σ hr hσ hφ => ?_⟩
  have h1 := (combinatoricsGraphDef_234.coreArithmeticDef_1122 n (ball ξ r) isOpen_ball).1 (f ∘ σ) (hh _ _ hσ) |>.2 ξ r hr subset_rfl
  have h2 : ∫⁻ z in ball ξ r, ENNReal.ofReal (‖(f ∘ σ) z‖ ^ 2) ≤ ENNReal.ofReal (Real.exp (φ (σ ξ) + M)) * m := by
    refine le_trans ?_ (mul_le_mul_right (integral_le_of_measurable_lem_4 measurableSet_ball hσ.2.2 _) _)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by linarith [hφ z hz]))
  rw [polynomial_rings_eq_lem_3602 ξ hr, ← ENNReal.ofReal_mul (by positivity)] at h1
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_toReal hm.ne, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.exp_add, mul_pow, ← pow_mul] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  simp only [Function.comp_apply] at h3
  linarith

end MatrixLinearNs2664

end Arithmetic2.MilnorWood.MatrixLinearNs116
