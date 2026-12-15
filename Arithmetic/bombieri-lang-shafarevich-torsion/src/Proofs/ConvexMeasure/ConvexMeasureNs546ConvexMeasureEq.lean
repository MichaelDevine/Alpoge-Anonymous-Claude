import Proofs.CoreArithmetic.HyperbolicCoreArithmeticEqPart4
import Proofs.ConvexMeasure.ConvexMeasureNs2006FinrankIntegralLe

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace Arithmetic2.Hyperbolic.ConvexMeasureNs546

open Arithmetic2.Hyperbolic

private theorem convex_measure_eq_lem_1946 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E)
    (t : ℝ) : derivDef_60 f y (t • v) = t ^ 2 * derivDef_60 f y v := by
  have hI : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  unfold derivDef_60
  rw [hI]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

theorem convex_measure_prop_of_diff_on_diff_lem_4 (hL : IsMatrixExistsPred148) {n : ℕ} {l Λ C : ℝ}
    (hC : ∀ R ≥ (3 : ℝ), ∀ v : Space2 n → ℝ, ContDiffOn ℝ ∞ v (ball 0 R) →
      (∀ y ∈ ball 0 R, ∀ u, l * matrixNormSumDef u ≤ derivDef_60 v y u ∧ derivDef_60 v y u ≤ Λ * matrixNormSumDef u) →
      ∃ h : Space2 n → ℂ, DifferentiableOn ℂ h (ball 0 R) ∧ 1 ≤ mass_2 (ball 0 1) (fun y => ‖h y‖ ^ 2) v ∧
        ∀ y ∈ ball (0 : Space2 n) (R - 1), ‖h y‖ ^ 2 * Real.exp (-v y) ≤ C * Real.exp (-(l / 8) * ‖y‖ ^ 2))
    {V : Space2 n → ℝ} {y : Space2 n} {s R : ℝ} (hs : 0 < s) (hR : 3 ≤ R)
    (hV : ∀ z ∈ ball y (R * s), ContDiffAt ℝ ∞ V z ∧
      ∀ u, l * matrixNormSumDef u ≤ s ^ 2 * derivDef_60 V z u ∧ s ^ 2 * derivDef_60 V z u ≤ Λ * matrixNormSumDef u) :
    ∃ H : Space2 n → ℂ, DifferentiableOn ℂ H (ball y (R * s)) ∧
      ENNReal.ofReal (s ^ (2 * n)) ≤ ∫⁻ z in ball y s, ENNReal.ofReal (‖H z‖ ^ 2 * Real.exp (-V z)) ∧
      ∀ z ∈ ball y ((R - 1) * s), ‖H z‖ ^ 2 * Real.exp (-V z) ≤
        C * Real.exp (-(l / 8) * (‖z - y‖ / s) ^ 2) := by
  set g : Space2 n → Space2 n := fun ζ => y + (s : ℂ) • ζ with hg
  have hgs : ∀ ζ : Space2 n, g ζ = y + s • ζ := fun ζ => by simp only [hg, Complex.coe_smul]
  have hmem : ∀ ζ ∈ ball (0 : Space2 n) R, g ζ ∈ ball y (R * s) := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ
    rw [hgs, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.le]
    calc s * ‖ζ‖ < s * R := mul_lt_mul_of_pos_left hζ hs
      _ = R * s := mul_comm _ _
  have hgd : ∀ ζ : Space2 n, HasFDerivAt g ((s : ℂ) • ContinuousLinearMap.id ℂ (Space2 n)) ζ := fun ζ =>
    ((hasFDerivAt_id ζ).const_smul (s : ℂ)).const_add y
  have hga : ∀ ζ : Space2 n, AnalyticAt ℂ g ζ := fun ζ =>
    analyticAt_const.add (analyticAt_id.const_smul (c := (s : ℂ)))
  have matrix_linear_mem_lem_2216 : ContDiff ℝ ∞ g := by
    have : g = fun ζ => y + s • ζ := funext hgs
    rw [this]
    exact contDiff_const.add (contDiff_id.const_smul s)
  set v : Space2 n → ℝ := V ∘ g with core_arithmetic_eq_lem_15176
  have hvc : ContDiffOn ℝ ∞ v (ball 0 R) := fun ζ hζ =>
    ((hV _ (hmem ζ hζ)).1.comp ζ matrix_linear_mem_lem_2216.contDiffAt).contDiffWithinAt
  have h_le_hyp_790 : ∀ ζ ∈ ball (0 : Space2 n) R, ∀ u, derivDef_60 v ζ u = s ^ 2 * derivDef_60 V (g ζ) u := by
    intro ζ hζ u
    rw [core_arithmetic_eq_lem_15176, hL.2.1 (Space2 n) (Space2 n) V g ζ u ((hV _ (hmem ζ hζ)).1.of_le (by norm_cast)) (hga ζ),
      (hgd ζ).fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, Complex.coe_smul]
    exact convex_measure_eq_lem_1946 V (g ζ) u s
  obtain ⟨h, h_nat_deg_le_hyp_12, h_step_hyp_53824, h_step_hyp_11700⟩ := hC R hR v hvc fun ζ hζ u => by
    rw [h_le_hyp_790 ζ hζ u]
    exact (hV _ (hmem ζ hζ)).2 u
  have hinv : ∀ z : Space2 n, g (s⁻¹ • (z - y)) = z := fun z => by
    rw [hgs, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, add_sub_cancel]
  have hinv' : ∀ ζ : Space2 n, s⁻¹ • (y + s • ζ - y) = ζ := fun ζ => by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  refine ⟨fun z => h (s⁻¹ • (z - y)), ?_, ?_, ?_⟩
  · refine h_nat_deg_le_hyp_12.comp ((differentiable_id.sub_const y).const_smul s⁻¹).differentiableOn ?_
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    show s⁻¹ • (z - y) ∈ ball (0 : Space2 n) R
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
    rw [inv_mul_lt_iff₀ hs]
    linarith
  · rw [ConvexMeasureNs2006.integral_eq_lem_146 _ y hs]
    have : ∫⁻ ζ in ball (0 : Space2 n) 1, ENNReal.ofReal (‖h (s⁻¹ • (y + s • ζ - y))‖ ^ 2 *
        Real.exp (-V (y + s • ζ))) = mass_2 (ball 0 1) (fun y => ‖h y‖ ^ 2) v := by
      unfold mass_2
      congr 1
      funext ζ
      rw [hinv', core_arithmetic_eq_lem_15176, Function.comp_apply, hgs]
    rw [this]
    calc ENNReal.ofReal (s ^ (2 * n)) = ENNReal.ofReal (s ^ (2 * n)) * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr
  · intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have hζ : s⁻¹ • (z - y) ∈ ball (0 : Space2 n) (R - 1) := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
        inv_mul_lt_iff₀ hs]
      linarith
    have key := h_step_hyp_11700 _ hζ
    rw [core_arithmetic_eq_lem_15176, Function.comp_apply, hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le)] at key
    simpa only [div_eq_inv_mul] using key

end Arithmetic2.Hyperbolic.ConvexMeasureNs546
