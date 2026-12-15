module

public import Proofs.ConvexMeasure.CoreArithmeticNs3408MatrixLinearEq

@[expose] public section

open Finset Real
noncomputable section
namespace PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs132
open LiouvilleMeasureExtraction LiouvilleMeasureExtraction.CoreArithmeticNs3408

private theorem convex_measure_le_lem_1712 (f : EuclideanPlaneR2 →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * coreArithmeticDef_940 θ p := by
  set z : ℂ := ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun p => ?_⟩
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f (EuclideanSpace.single 0 1) := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f (EuclideanSpace.single 1 1) := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, coreArithmeticDef_940, ← h0, ← h1]
  ring

theorem convex_measure_mem_lem_496 {K : Set EuclideanPlaneR2} (hK : K.Finite) {p : EuclideanPlaneR2}
    (h : ∀ θ, ∃ q ∈ K, coreArithmeticDef_940 θ p ≤ coreArithmeticDef_940 θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hf⟩ := convex_measure_le_lem_1712 f
  obtain ⟨q, hq, hpq⟩ := h θ
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [mul_le_mul_of_nonneg_left hpq hr]

theorem cont_norm_abs_mem_lem (n : ℕ) (e : ℕ → EuclideanPlaneR2) :
    Continuous fun θ => ∑ i ∈ range n, |coreArithmeticDef_940 θ (e i)| :=
  continuous_finsetSum _ fun i _ => (cont_eq_lem_104 (e i)).abs

theorem norm_abs_sum_mem_lem_2 (n : ℕ) (e : ℕ → EuclideanPlaneR2) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |coreArithmeticDef_940 θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (cont_eq_lem_104 (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => norm_abs_integral_eq_lem (e i) 0

theorem cont_eq_lem_268 {K : Set EuclideanPlaneR2} (hK : Bornology.IsBounded K) :
    Continuous fun θ => coreArithmeticDef_100 K θ + coreArithmeticDef_100 K (θ + π) :=
  (cont_abs_eq_lem_2 hK).add ((cont_abs_eq_lem_2 hK).comp (continuous_id.add continuous_const))

theorem norm_sum_le_of_abs_lem_2 {K : Set EuclideanPlaneR2} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → EuclideanPlaneR2} (h : ∀ φ, ∑ i ∈ range n, |coreArithmeticDef_940 φ (e i)| ≤ 2 * (coreArithmeticDef_100 K φ + coreArithmeticDef_100 K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * integralDef_36 K := by
  have hi := integral_le_of_cont_lem_10 (by positivity : (0 : ℝ) ≤ 0 + π) (cont_norm_abs_mem_lem n e)
    (continuous_const.mul (cont_eq_lem_268 hK)) fun φ _ => h φ
  simp only [Pi.mul_apply] at hi
  rw [norm_abs_sum_mem_lem_2, intervalIntegral.integral_const_mul, ← integral_eq_lem_374 hK] at hi
  linarith

theorem norm_sum_le_of_abs_lem_4 {K : Set EuclideanPlaneR2} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → EuclideanPlaneR2} {δ : ℝ}
    (h : ∀ φ, 2 * (coreArithmeticDef_100 K φ + coreArithmeticDef_100 K (φ + π)) ≤ ∑ i ∈ range n, |coreArithmeticDef_940 φ (e i)| + δ) :
    2 * integralDef_36 K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hi := integral_le_of_cont_lem_10 (by positivity : (0 : ℝ) ≤ 0 + π)
    (continuous_const.mul (cont_eq_lem_268 hK))
    ((cont_norm_abs_mem_lem n e).add continuous_const) fun φ _ => h φ
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← integral_eq_lem_374 hK, intervalIntegral.integral_add
    ((cont_norm_abs_mem_lem n e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    norm_abs_sum_mem_lem_2, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

end PlacedTensorLiouville.ExpanderPlaquetteDuality.CoreArithmeticNs132
