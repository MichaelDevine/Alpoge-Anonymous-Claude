module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodLeSum
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart33
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem matrix_linear_exists_lem_456 {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ)
    (h_le_hyp_10488 : θ ≤ 1) (h_eq_hyp_4880 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ h_step_hyp_18052 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.primeDef_126 P T₀ ⊞₂ A.primeDef_126 P h_step_hyp_18052 = 0)
    (hF : ∀ v, A.primeDef_126 P F₁ ⊞₂ A.primeDef_126 P (F₂ v) = A.primeDef_126 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : ConvexMeasureNs836 y R) (hx : ∀ v, ConvexMeasureNs836 (x v) R) {δ : ℝ} (h_step_hyp_37684 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - D.matrixLinearDef_38.matrix_linear_le_lem_12)
    (h₂ : ∀ v, α₂ ≤ D.matrixLinearDef_38.matrixDef_630 (convexMeasureDef_306 (u v)) (x v) R) (hb : -b ≤ ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052)
    (hr : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ r) (v : ZMod P) :
    CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤
      (1 + 1 / θ) * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_step_hyp_39250
  have h_step_hyp_56588 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_le_hyp_5262 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_step_hyp_56588.le
  have h_step_hyp_12678 : κ * lo = hi := by rw [h_step_hyp_39250]; field_simp
  have hδ : 0 ≤ δ := le_trans dist_nonneg h_step_hyp_37684
  have hr0 : 0 ≤ r := le_trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : ZMod P, ∑ w, CoreArithmeticNs28 P D.matrixLinearDef_38 w q ≤ κ * CoreArithmeticNs28 P D.matrixLinearDef_38 v' q + o' := by
    intro v'
    set p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P := (convexMeasureDef_372 P v', 1) with h_step_hyp_616
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := coreArithmeticDef_1612 P D.matrixLinearDef_38 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have h_le_hyp_10888 : norm_integral_eq_of_measurable_lem H ≤ r := by
      have h_step_hyp_28838 := core_arithmetic_eq_lem_11348 P D.matrixLinearDef_38 hp hp'
      have h1 : norm_integral_eq_of_measurable_lem H ^ 2 = norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
        rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, hH, h_step_hyp_28838]
      have ha := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 H
      have hb' := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1))
      nlinarith
    have hI := zmod_le_of_sum_lem P D.matrixLinearDef_38 hy q hp
    have h_step_hyp_47430 := zmod_le_lem_50 P D.matrixLinearDef_38 (u v') (hx v') hq
    rw [hu v'] at h_step_hyp_47430
    have hpos := sum_le_lem_520 P D hp h_step_hyp_18052
    have h_mem_hyp_1012 := CoreArithmeticNs3666.convex_measure_le_lem_3684 H (A.primeDef_126 P T₀) (A.primeDef_126 P h_step_hyp_18052)
    rw [hT, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128] at h_mem_hyp_1012
    have h_eq_hyp_5354 := CoreArithmeticNs3666.convex_measure_le_lem_3684 H (A.primeDef_126 P F₁) (A.primeDef_126 P (F₂ v'))
    rw [hF v'] at h_eq_hyp_5354
    have hy1 : |tensorLiouvilleDef_126 H (A.primeDef_126 P y) - tensorLiouvilleDef_126 H (A.primeDef_126 P (hi • F₁))| ≤ norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P y) (A.primeDef_126 P (hi • F₁)) :=
      CoreArithmeticNs3666.abs_le_lem_896 _ _ _
    have hx1 : |tensorLiouvilleDef_126 H (A.primeDef_126 P (x v')) - tensorLiouvilleDef_126 H (A.primeDef_126 P (lo • F₂ v'))| ≤
        norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P (x v')) (A.primeDef_126 P (lo • F₂ v')) := CoreArithmeticNs3666.abs_le_lem_896 _ _ _
    have hdy : dist (A.primeDef_126 P y) (A.primeDef_126 P (hi • F₁)) ≤ δ := le_trans (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P _ _) h_step_hyp_37684
    have hdx : dist (A.primeDef_126 P (x v')) (A.primeDef_126 P (lo • F₂ v')) ≤ δ := le_trans (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P _ _) (hxd v')
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at hy1
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at hdy
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at hx1
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at hdx
    have hny : norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P y) (hi • A.primeDef_126 P F₁) ≤ r * δ :=
      mul_le_mul h_le_hyp_10888 hdy dist_nonneg hr0
    have hnx : norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P (x v')) (lo • A.primeDef_126 P (F₂ v')) ≤ r * δ :=
      mul_le_mul h_le_hyp_10888 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * tensorLiouvilleDef_126 H (A.primeDef_126 P (F₂ v')) ≥ α₂ - CoreArithmeticNs28 P D.matrixLinearDef_38 v' q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * tensorLiouvilleDef_126 H (A.primeDef_126 P (F₂ v')) ≥ κ * (α₂ - CoreArithmeticNs28 P D.matrixLinearDef_38 v' q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_le_hyp_5262
      rw [← h_step_hyp_12678]; nlinarith [this]
    have hbt : tensorLiouvilleDef_126 H (A.primeDef_126 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * tensorLiouvilleDef_126 H (A.primeDef_126 P F₁) ≤ (hi : ℝ) * (b - tensorLiouvilleDef_126 H (A.primeDef_126 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, h_step_hyp_47430, hy2, hny, hc', ha]
  obtain ⟨core_arithmetic_eq_lem_9548, -, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image Finset.univ (fun w => CoreArithmeticNs28 P D.matrixLinearDef_38 w q) Finset.univ_nonempty
  set m := CoreArithmeticNs28 P D.matrixLinearDef_38 core_arithmetic_eq_lem_9548 q with hm
  have hm0 : 0 ≤ m := mono_zmod_le_lem P D.matrixLinearDef_38 core_arithmetic_eq_lem_9548 q
  have hsum : ((P : ℕ) : ℝ) * m ≤ ∑ w, CoreArithmeticNs28 P D.matrixLinearDef_38 w q := by
    have := Finset.sum_le_sum fun w (hw : w ∈ Finset.univ) => artin_galois_exists_of_submodule_matrix_lem w hw
    rwa [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
  have core_arithmetic_eq_lem_15176 : CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤ ∑ w, CoreArithmeticNs28 P D.matrixLinearDef_38 w q :=
    Finset.single_le_sum (fun w _ => mono_zmod_le_lem P D.matrixLinearDef_38 w q) (Finset.mem_univ v)
  have hk := key core_arithmetic_eq_lem_9548
  have h_card_le_hyp_188 : κ * m ≤ ((P : ℕ) : ℝ) * (1 - θ) * m := mul_le_mul_of_nonneg_right h_eq_hyp_4880 hm0
  set M := max o' 0 with hM
  have h_step_hyp_46306 : o' ≤ M := le_max_left _ _
  have prop_fld_1538 : 0 ≤ M := le_max_right _ _
  have h_eq_hyp_274 : ((P : ℕ) : ℝ) * m * θ ≤ M := by nlinarith
  have h_step_hyp_1450 : ((P : ℕ) : ℝ) * m ≤ M / θ := by rw [le_div_iff₀ hθ]; linarith
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_deriv_norm_le_hyp_2 : ((P : ℕ) : ℝ) * (1 - θ) * m ≤ ((P : ℕ) : ℝ) * m := by
    nlinarith [mul_nonneg (mul_nonneg hP0 hθ.le) hm0]
  have : (1 + 1 / θ) * M = M / θ + M := by field_simp; ring
  rw [this]
  linarith

end AnalyticZeroFree
