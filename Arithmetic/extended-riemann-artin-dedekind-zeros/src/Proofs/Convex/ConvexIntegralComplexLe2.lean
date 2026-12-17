module

public import Proofs.Measure.MeasureIntegralComplex24

@[expose] public section

open Finset Real
noncomputable section
namespace aux_sym_4249.AuxNs389.aux_sym_239
open AuxNs65 AuxNs65.AuxNs5795

private theorem aux_lem_13343 (f : AuxNs119 →L[ℝ] ℝ) : ∃ r θ : ℝ, 0 ≤ r ∧ ∀ p, f p = r * aux_sym_3581 θ p := by
  set z : ℂ := ⟨f (EuclideanSpace.single 0 1), f (EuclideanSpace.single 1 1)⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun p => ?_⟩
  have hp : p = p 0 • EuclideanSpace.single 0 1 + p 1 • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  have h0 : ‖z‖ * cos z.arg = f (EuclideanSpace.single 0 1) := Complex.norm_mul_cos_arg z
  have h1 : ‖z‖ * sin z.arg = f (EuclideanSpace.single 1 1) := Complex.norm_mul_sin_arg z
  conv_lhs => rw [hp]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, aux_sym_3581, ← h0, ← h1]
  ring

theorem convex_mem_lem_4 {K : Set AuxNs119} (hK : K.Finite) {p : AuxNs119}
    (h : ∀ θ, ∃ q ∈ K, aux_sym_3581 θ p ≤ aux_sym_3581 θ q) : p ∈ convexHull ℝ K := by
  by_contra hp
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ K)
    (hK.isCompact_convexHull ℝ).isClosed hp
  obtain ⟨r, θ, hr, hf⟩ := aux_lem_13343 f
  obtain ⟨q, hq, hpq⟩ := h θ
  have hq' := hfu q (subset_convexHull ℝ K hq)
  rw [hf] at hq' hu
  nlinarith [mul_le_mul_of_nonneg_left hpq hr]

theorem continuous_sum_mem_lem_2 (n : ℕ) (e : ℕ → AuxNs119) :
    Continuous fun θ => ∑ i ∈ range n, |aux_sym_3581 θ (e i)| :=
  continuous_finsetSum _ fun i _ => (continuous_lem_50 (e i)).abs

theorem integral_norm_eq_lem (n : ℕ) (e : ℕ → AuxNs119) :
    ∫ θ in (0 : ℝ)..0 + π, ∑ i ∈ range n, |aux_sym_3581 θ (e i)| = 2 * ∑ i ∈ range n, ‖e i‖ := by
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_lem_50 (e i)).abs.intervalIntegrable _ _, mul_sum]
  exact sum_congr rfl fun i _ => integral_norm_eq_lem_3 (e i) 0

theorem continuous_lem_162 {K : Set AuxNs119} (hK : Bornology.IsBounded K) :
    Continuous fun θ => aux_decl_429 K θ + aux_decl_429 K (θ + π) :=
  (continuous_lem_33 hK).add ((continuous_lem_33 hK).comp (continuous_id.add continuous_const))

theorem norm_sum_le_lem_10 {K : Set AuxNs119} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → AuxNs119} (h : ∀ φ, ∑ i ∈ range n, |aux_sym_3581 φ (e i)| ≤ 2 * (aux_decl_429 K φ + aux_decl_429 K (φ + π))) :
    ∑ i ∈ range n, ‖e i‖ ≤ 2 * aux_sym_8658 K := by
  have hi := integral_le_of_continuous_lem_5 (by positivity : (0 : ℝ) ≤ 0 + π) (continuous_sum_mem_lem_2 n e)
    (continuous_const.mul (continuous_lem_162 hK)) fun φ _ => h φ
  simp only [Pi.mul_apply] at hi
  rw [integral_norm_eq_lem, intervalIntegral.integral_const_mul, ← integral_eq_lem_96 hK] at hi
  linarith

theorem norm_sum_le_lem_11 {K : Set AuxNs119} (hK : Bornology.IsBounded K) {n : ℕ}
    {e : ℕ → AuxNs119} {δ : ℝ}
    (h : ∀ φ, 2 * (aux_decl_429 K φ + aux_decl_429 K (φ + π)) ≤ ∑ i ∈ range n, |aux_sym_3581 φ (e i)| + δ) :
    2 * aux_sym_8658 K ≤ ∑ i ∈ range n, ‖e i‖ + π * δ / 2 := by
  have hi := integral_le_of_continuous_lem_5 (by positivity : (0 : ℝ) ≤ 0 + π)
    (continuous_const.mul (continuous_lem_162 hK))
    ((continuous_sum_mem_lem_2 n e).add continuous_const) fun φ _ => h φ
  simp only [Pi.mul_apply, Pi.add_apply] at hi
  rw [intervalIntegral.integral_const_mul, ← integral_eq_lem_96 hK, intervalIntegral.integral_add
    ((continuous_sum_mem_lem_2 n e).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_norm_eq_lem, intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith

end aux_sym_4249.AuxNs389.aux_sym_239
