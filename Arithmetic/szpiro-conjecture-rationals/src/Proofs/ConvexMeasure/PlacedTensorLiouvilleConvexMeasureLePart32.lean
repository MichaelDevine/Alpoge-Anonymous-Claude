module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart36
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart41
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrable

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs170 CoreArithmeticNs170.Sub
namespace ConvexMeasureNs2026.ConvexMeasureNs2024

section h_step_hyp_56788
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_2814 {f g k : L → ℝ} (linear_recurrence_eq_lem_96 : f ⊥ = 0) (matrixLinearDef_936 : g ⊥ = 0) (linear_recurrence_eq_lem_476 : k ⊥ = 0) (top : f ⊤ - g ⊤ = k ⊤)
    (le : ∀ S, f S - g S ≤ k S) {x : FilteredRingGrading L} (hx : (Set.range x.step).Finite) :
    FilteredRingGrading.integralDef_30 f x - FilteredRingGrading.integralDef_30 g x ≤ FilteredRingGrading.integralDef_30 k x := by
  have hf := ConvexMeasureNs2080.integrable_le_lem_12 linear_recurrence_eq_lem_96 hx
  have hg := ConvexMeasureNs2080.integrable_le_lem_12 matrixLinearDef_936 hx
  have hk := ConvexMeasureNs2080.integrable_le_lem_12 linear_recurrence_eq_lem_476 hx
  rw [ConvexMeasureNs2080.integral_le_of_integrable_lem_6 hf, ConvexMeasureNs2080.integral_le_of_integrable_lem_6 hg, ConvexMeasureNs2080.integral_le_of_integrable_lem_6 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  dsimp only
  split_ifs <;> linarith [le (x.step a)]
end h_step_hyp_56788

variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c : ConvexMeasureNs20 M} {F : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

private theorem convex_measure_le_lem_2312 (y : M.F) (i : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    ConvexMeasureNs1758.convex_measure_le_lem_46 s y (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) - ConvexMeasureNs1758.convex_measure_le_lem_46 s ((Λ.Q j)⁻¹ • c.z) (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h))) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have scale : ∀ w : M.F, ((Λ.q ^ i : ℕ) : ℝ≥0) • w = Λ.Q (j + i) • (Λ.Q j)⁻¹ • w := fun w => by
    have := (Λ.core_arithmetic_le_lem_6550 j).ne'
    rw [← mul_smul]
    congr 1
    simp only [ConvexMeasureNs412.Q, pow_add, Nat.cast_mul] at this ⊢
    rw [mul_right_comm, mul_inv_cancel₀ this, one_mul]
  have core_arithmetic_le_of_poly_lem_2 : ∀ w, (c.smul (Λ.q ^ i)).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 w = c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 w := fun w =>
    FilteredRingGrading.ext (funext fun a => hF.convex_measure_le_lem_2618 i _)
  have count := 𝔟.convex_measure_le_lem_3764 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [core_arithmetic_le_of_poly_lem_2, matrix_linear_eq_lem_13718, matrix_linear_ne_zero_lem_238, scale, scale, ConvexMeasureNs826.ConvexMeasureNs2184.convexMeasureDef_370, FilteredRingGrading.convex_measure_eq_zero_lem_1044, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_5064] at count
  rw [ConvexMeasureNs1758.convex_measure_eq_lem_1518, ConvexMeasureNs1758.convex_measure_eq_lem_1518, hF.gen, MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, ← sub_div, div_le_iff₀' (NNReal.coe_pos.2 (Λ.core_arithmetic_le_lem_6550 _))]
  exact count

theorem convex_measure_le_lem_444 (y : M.F) (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1758.convex_measure_le_lem_46 s y x - ConvexMeasureNs1758.convex_measure_le_lem_46 s ((Λ.Q j)⁻¹ • c.z) x ≤
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (F x)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  refine sub_nonpos.1 (ConvexMeasureNs2062.core_arithmetic_le_lem_3214 (convex_measure_mem_lem_114 j)
    (f := fun x => ConvexMeasureNs1758.convex_measure_le_lem_46 s y x - ConvexMeasureNs1758.convex_measure_le_lem_46 s z x - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (F x)) w) (fun x ε hε => ?_) ?_ x)
  · have pos : 0 < norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem w + 1 := by linarith [convex_measure_eq_zero_lem_728 y, convex_measure_eq_zero_lem_728 z, convex_measure_eq_zero_lem_728 w]
    refine ⟨(ε / (norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem w + 1)) ^ 2, by positivity, fun x' sum_ne_zero_of_abs_lem => ?_⟩
    have root : √(ConvexMeasureNs2062.convexMeasureDef_34 x x') ≤ ε / (norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem w + 1) := Real.sqrt_le_iff.2 ⟨by positivity, sum_ne_zero_of_abs_lem.le⟩
    have h₁ := ConvexMeasureNs1758.matrix_linear_le_lem_660 s y x x'
    have h₂ := ConvexMeasureNs1758.matrix_linear_le_lem_660 s z x' x
    have h₃ := (abs_le.1 (FilteredRingGrading.abs_le_lem_810 (F x)                 (F x') w)).1
    have h₄ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt     (hF.cont_le_lem_22 x x')) (convex_measure_eq_zero_lem_728 w)
    rw [ConvexMeasureNs2062.convex_measure_le_lem_2826] at h₂
    rw [le_div_iff₀ pos] at root
    nlinarith [Real.sqrt_nonneg (ConvexMeasureNs2062.convexMeasureDef_34 x x')]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    exact sub_nonpos.2 (hF.convex_measure_le_lem_2312 y i 𝔟 h)

theorem matrix_linear_le_lem_660 (y : M.F) (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s y ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (FilteredRingGrading.convex_measure_prop_lem_10 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  have cont : ∀ u : M.F, Continuous (ConvexMeasureNs1422.convex_measure_le_lem_46 s u : ConvexMeasureNs1422 Λ M → ℝ) := fun u =>
    (LipschitzWith.of_le_add_mul ⟨norm_integral_eq_of_measurable_lem u, convex_measure_eq_zero_lem_728 u⟩ fun ξ η =>
      sub_le_iff_le_add'.1 (ConvexMeasureNs1422.convex_measure_le_lem_782 ξ η s u)).continuous
  refine FilteredRingGrading.abs_eq_lem_1412.induction (P := fun ξ => ConvexMeasureNs1422.convex_measure_le_lem_46 s y ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s z ξ ≤
    tensorLiouvilleDef_126 w (FilteredRingGrading.convex_measure_prop_lem_10 F hF.val hF.top ξ)) (fun ξ hξ => ?_) (isClosed_le ((cont y).sub (cont z))
      (cont_eq_lem_206.comp (continuous_const.prodMk (FilteredRingGrading.convex_measure_eq_lem_5148 F hF.val hF.top).continuous))) ξ
  have top : ∀ u : M.F, ConvexMeasureNs1758.convex_measure_le_lem_46 s u (⊤ : ConvexMeasureNs1758 Λ M) = u.integrable_integral_eq_of_tendsto_lem := fun u => by rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_lem_2104]
  have bot : ∀ u : M.F, ConvexMeasureNs1758.convex_measure_le_lem_46 s u (⊥ : ConvexMeasureNs1758 Λ M) = 0 := fun u => by
    rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616, ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]
  have artin_galois_eq_lem_4804 : y.integrable_integral_eq_of_tendsto_lem = z.integrable_integral_eq_of_tendsto_lem + w.integrable_integral_eq_of_tendsto_lem := by
    have law : (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := by rw [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_4110, FilteredRingGrading.integrable_integral_eq_of_tendsto_lem]
    rw [hw, FilteredRingGrading.convex_measure_eq_lem_1062, (c.matrix_linear_eq_lem_3368.smul _).integrable_integral_eq_of_tendsto_lem, law]
    ring
  have le := convex_measure_le_lem_2814 (k := fun x => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (F x)) w) (bot y) (bot z)
    (by rw [hF.IsWittSubspaceLePred2, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]) (by rw [top, top, hF.top, FilteredRingGrading.convex_measure_eq_lem_2104, artin_galois_eq_lem_4804, add_sub_cancel_left])
    (hF.convex_measure_le_lem_444 y) hξ
  rw [convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_lt_lem_368]
  simpa only [ConvexMeasureNs1422.convex_measure_le_lem_46, FilteredRingGrading.integralDef_30, FilteredRingGrading.convex_measure_eq_lem_466, hF.top] using le
end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
