module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart81
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart86
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4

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
  rw [ConvexMeasureNs2080.integral_le_of_integrable_lem_6 hf, ConvexMeasureNs2080.integral_le_of_integrable_lem_6 hg,
    ConvexMeasureNs2080.integral_le_of_integrable_lem_6 hk, ← integral_sub hf hg]
  refine integral_mono (hf.sub hg) hk fun a => ?_
  have := le (x.step a)
  dsimp only
  split_ifs <;> linarith
end h_step_hyp_56788

variable {K : Type} [Field K] [Infinite K] {Λ : ConvexMeasureNs412 K} {M : ConvexMeasureNs826.{0} K}

namespace ConvexMeasureNs1700
variable {j : ℕ} {s : OnePoint K} {c : ConvexMeasureNs20 M} {F : ConvexMeasureNs1758 Λ M →o M.Sub Unit} (hF : ConvexMeasureNs1700 j s c F)
include hF

private theorem convex_measure_le_lem_2312 (y : M.F) (i : ℕ) (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    ConvexMeasureNs1758.convex_measure_le_lem_46 s y (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) - ConvexMeasureNs1758.convex_measure_le_lem_46 s ((Λ.Q j)⁻¹ • c.z) (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h))) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  have hQ : Λ.Q (j + i) = ((Λ.q ^ i : ℕ) : ℝ≥0) * Λ.Q j := by simp only [ConvexMeasureNs412.Q, pow_add]; push_cast; ring
  have mvpoly_poly_supp_mem_lem_114 : ∀ u : M.F, Λ.Q (j + i) • (Λ.Q j)⁻¹ • u = ((Λ.q ^ i : ℕ) : ℝ≥0) • u := fun u => by
    rw [smul_smul, hQ, mul_assoc, mul_inv_cancel₀ (Λ.core_arithmetic_le_lem_6550 j).ne', mul_one]
  have hd : ∀ u : M.F, (c.smul (Λ.q ^ i)).core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 u = c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 u := fun u =>
    FilteredRingGrading.ext (funext fun a => hF.convex_measure_le_lem_2618 i (u.step a))
  have key := MatrixLinearNs1896.convex_measure_le_lem_3764 (lin_indep_det_exists_of_matrix_lem (Λ.matrix_linear_exists_of_poly_lem (j + i) s)) 𝔟 (c.smul (Λ.q ^ i)) (Λ.Q (j + i) • y)
  rw [matrix_linear_eq_lem_13718, ← mvpoly_poly_supp_mem_lem_114, matrix_linear_ne_zero_lem_238, ← mvpoly_poly_supp_mem_lem_114, hd, ConvexMeasureNs826.ConvexMeasureNs2184.core_arithmetic_eq_lem_14476, ← convex_measure_eq_lem_5054, convex_measure_eq_lem_5064] at key
  rw [ConvexMeasureNs1758.convex_measure_eq_lem_1518, ConvexMeasureNs1758.convex_measure_eq_lem_1518, MatrixLinearNs1896.convexMeasureDef_384, MatrixLinearNs1896.convexMeasureDef_384, hF.gen i 𝔟 h, ← sub_div,
    div_le_iff₀ (by exact_mod_cast Λ.core_arithmetic_le_lem_6550 (j + i)), convexMeasureDef_212, mul_comm]
  exact key

theorem convex_measure_le_lem_444 (y : M.F) (x : ConvexMeasureNs1758 Λ M) : ConvexMeasureNs1758.convex_measure_le_lem_46 s y x - ConvexMeasureNs1758.convex_measure_le_lem_46 s ((Λ.Q j)⁻¹ • c.z) x ≤
    tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (F x)) (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z') := by
  set z := (Λ.Q j)⁻¹ • c.z with hz
  set w := c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z' with hw
  set C := norm_integral_eq_of_measurable_lem y + norm_integral_eq_of_measurable_lem z + norm_integral_eq_of_measurable_lem w
  have hC : 0 ≤ C := by have := convex_measure_eq_zero_lem_728 y; have := convex_measure_eq_zero_lem_728 z; have := convex_measure_eq_zero_lem_728 w; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, ⟨i, 𝔟, h, rfl⟩, hb⟩ := convex_measure_mem_lem_114 j x ((ε / (C + 1)) ^ 2) (by positivity)
  set t := √(ConvexMeasureNs2062.convexMeasureDef_34 x (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h))
  have ht : t ≤ ε / (C + 1) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ ε / (C + 1))] using Real.sqrt_le_sqrt hb.le
  have h1 := ConvexMeasureNs1758.matrix_linear_le_lem_660 s y x (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h)
  have h2 := ConvexMeasureNs1758.matrix_linear_le_lem_660 s z (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h) x
  have h3 := convex_measure_le_lem_2312 hF y i 𝔟 h
  rw [← hz, ← hw] at h3
  have h4 := (abs_le.1 (FilteredRingGrading.abs_le_lem_810 (F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h)) (F x) w)).2
  have h5 : √(ConvexMeasureNs2062.convexMeasureDef_34 (F (ConvexMeasureNs1758.gen Λ (j + i) 𝔟 h)) (F x)) ≤ t := by
    exact (Real.sqrt_le_sqrt (hF.cont_le_lem_22 _ _)).trans_eq (by rw [ConvexMeasureNs2062.convex_measure_le_lem_2826])
  rw [ConvexMeasureNs2062.convex_measure_le_lem_2826] at h2
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left h5 (convex_measure_eq_zero_lem_728 w)
  have h7 : C * t ≤ ε := by
    calc C * t ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left ht hC
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  nlinarith

theorem matrix_linear_le_lem_660 (y : M.F) (ξ : ConvexMeasureNs1422 Λ M) : ConvexMeasureNs1422.convex_measure_le_lem_46 s y ξ - ConvexMeasureNs1422.convex_measure_le_lem_46 s ((Λ.Q j)⁻¹ • c.z) ξ ≤
    tensorLiouvilleDef_126 (c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z') (FilteredRingGrading.convex_measure_prop_lem_10 F hF.val hF.top ξ) := by
  set z := (Λ.Q j)⁻¹ • c.z
  set w := c.core_arithmetic_le_of_poly_lem_2.convexMeasureDef_370 y ⊞₂ (Λ.Q j)⁻¹ • c.z'
  have h_step_hyp_59666 : ∀ u : M.F, ConvexMeasureNs1758.convex_measure_le_lem_46 s u (⊥ : ConvexMeasureNs1758 Λ M) = 0 := fun u => by
    rw [← ConvexMeasureNs1758.convex_measure_eq_lem_7616 (Λ := Λ), ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]
  have ctop : ∀ u : M.F, ConvexMeasureNs1758.convex_measure_le_lem_46 s u (⊤ : ConvexMeasureNs1758 Λ M) = u.integrable_integral_eq_of_tendsto_lem := fun u => by
    rw [← ConvexMeasureNs1758.convex_measure_eq_lem_700 (Λ := Λ), ConvexMeasureNs1758.convex_measure_eq_zero_lem_108, FilteredRingGrading.convex_measure_eq_lem_2104]
  have cont : ∀ u : M.F, Continuous fun η : ConvexMeasureNs1422 Λ M => ConvexMeasureNs1422.convex_measure_le_lem_46 s u η := fun u =>
    (LipschitzWith.of_le_add_mul' (norm_integral_eq_of_measurable_lem u) fun η η' => by
      linarith [ConvexMeasureNs1422.convex_measure_le_lem_782 η η' s u]).continuous
  have polynomial_rings_eq_lem_148 : IsClosed {η : ConvexMeasureNs1422 Λ M | ConvexMeasureNs1422.convex_measure_le_lem_46 s y η - ConvexMeasureNs1422.convex_measure_le_lem_46 s z η ≤ tensorLiouvilleDef_126 w (FilteredRingGrading.convex_measure_prop_lem_10 F hF.val hF.top η)} :=
    isClosed_le ((cont y).sub (cont z))
      (cont_eq_lem_206.comp (continuous_const.prodMk (FilteredRingGrading.convex_measure_eq_lem_5148 F hF.val hF.top).continuous))
  refine polynomial_rings_eq_lem_148.closure_subset_iff.2 (fun η hη => ?_) (FilteredRingGrading.abs_eq_lem_1412 ξ)
  have e : tensorLiouvilleDef_126 w (FilteredRingGrading.convex_measure_prop_lem_10 F hF.val hF.top η) = FilteredRingGrading.integralDef_30 (fun x => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator (F x)) w) η := by
    rw [convex_measure_eq_lem_500, FilteredRingGrading.convex_measure_lt_lem_368]; simp only [FilteredRingGrading.integralDef_30, FilteredRingGrading.convex_measure_eq_lem_466, hF.top]
  simp only [Set.mem_ofPred_eq, ConvexMeasureNs1422.convex_measure_le_lem_46, e]
  refine convex_measure_le_lem_2814 (h_step_hyp_59666 y) (h_step_hyp_59666 z) (by rw [hF.IsWittSubspaceLePred2, FilteredRingGrading.convex_measure_eq_zero_lem_478, convex_measure_eq_zero_lem_578]) ?_ (hF.convex_measure_le_lem_444 y) hη
  rw [ctop, ctop, hF.top, FilteredRingGrading.convex_measure_eq_lem_2104, FilteredRingGrading.convex_measure_eq_lem_1062, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_242, FilteredRingGrading.integral_le_lem_12, FilteredRingGrading.integral_le_lem_12,
    c.matrix_linear_eq_lem_3368.integrable_integral_eq_of_tendsto_lem]
  ring
end ConvexMeasureNs1700

end ConvexMeasureNs2026.ConvexMeasureNs2024
end PlacedTensorLiouville
