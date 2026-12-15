module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart29

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232)

theorem card_le_lem_90 {x x' : w.A.M.F} {R R' B B' e e' δ S : ℝ} (hx : w.ConvexMeasureNs14 x R B e)
    (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ y z : w.A.M.F, dist y x ≤ e + 2 * δ ∧ dist z x' ≤ e' + 2 * δ ∧ w.A.ConvexMeasureReductionNs2 (y ⊞₂ z) ∧
      ConvexMeasureExactNs (y ⊞₂ z) (R + R' + 4 * δ) ∧ w.d.D (y ⊞₂ z) ≤ B + B' + 2000 * S * (2 * S / δ) ∧
      ∀ (ω : ConvexMeasureNs10) (K : ℝ), 0 < K → ω.ConvexMeasureNs2124 ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
        dist (w.A.primeDef_126 P (y ⊞₂ z)) (w.A.primeDef_126 P y ⊞₂ w.A.primeDef_126 P z) ^ 2 ≤ 8 * S * K ∧
          dist y z ^ 2 ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) ^ 2 + 8 * S * K := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_norm_lt_hyp_44⟩ := hx'
  obtain ⟨y, z, f, h1, h2, h3, h4, h5, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, h_step_hyp_26672⟩ := PlacedTensorLiouville.MatrixLinearNs370.log_prime_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hy₀ hz₀ hδ hS hS'
  have h_step_hyp_14068 : 0 ≤ R := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.tensor_liouville_le_lem_6 hy₀.range (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_2252 _)
  have hS0 : 0 ≤ S := by linarith
  refine ⟨y, z, (dist_triangle y y₀ x).trans (by linarith), (dist_triangle z z₀ x').trans (by linarith), h3, h4,
    h5, ?_⟩
  intro ω K hK
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω (ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω f core_arithmetic_eq_zero_lem_46 hK (matrix_eq_lem_1888 ω.S)) le_rfl ?_
  intro P _ hP
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP.le (by positivity)
  exact ⟨(h_step_hyp_26672 P).1.trans hSK, (h_step_hyp_26672 P).2.trans (by linarith)⟩

theorem sqrt_le_of_card_lem {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.ConvexMeasureNs14 x R B e)
    (hx' : w.ConvexMeasureNs14 x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : ConvexMeasureNs10) (h : ω.ConvexMeasureNs2124 ε fun P => dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    dist x x' ≤ η + 2 * (e + e' + 4 * δ) + Real.sqrt (8 * S * K) := by
  obtain ⟨y₀, hy₀, hdy⟩ := hx
  obtain ⟨z₀, hz₀, h_norm_lt_hyp_44⟩ := hx'
  obtain ⟨y, z, f, h1, h2, -, -, -, core_arithmetic_eq_zero_lem_46, matrix_eq_lem_1888, h_step_hyp_26672⟩ := PlacedTensorLiouville.MatrixLinearNs370.log_prime_sum_exists_lem w.witt_subspace_eq_of_mvpoly_poly_lem_350 hy₀ hz₀ hδ hS hS'
  have h_step_hyp_14068 : 0 ≤ R := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureExactNs.tensor_liouville_le_lem_6 hy₀.range (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_2252 _)
  have hS0 : 0 ≤ S := by linarith
  have hm := ConvexMeasureNs10.core_arithmetic_lt_of_log_prime_lem ω f core_arithmetic_eq_zero_lem_46 hK (matrix_eq_lem_1888 ω.S)
  obtain ⟨P, -, hP1, hP2⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 ω h hm) hε
  have hyx : dist y x ≤ e + 2 * δ := (dist_triangle y y₀ x).trans (by linarith)
  have hzx : dist z x' ≤ e' + 2 * δ := (dist_triangle z z₀ x').trans (by linarith)
  have hr1 := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P y x
  have norm_le_lem_480 := PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P x' z
  have h_deg_eq_hyp : dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) ≤ e + 2 * δ + η + (e' + 2 * δ) := by
    have := dist_triangle4 (w.A.primeDef_126 P y) (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') (w.A.primeDef_126 P z)
    rw [dist_comm x' z] at norm_le_lem_480
    linarith
  have hSK : 8 * S * f P ≤ 8 * S * K := mul_le_mul_of_nonneg_left hP2.le (by positivity)
  have hsq : dist y z ^ 2 ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) ^ 2 + 8 * S * K := (h_step_hyp_26672 P).2.trans (by linarith)
  set s := Real.sqrt (8 * S * K) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have det_eq_lem_132 : s ^ 2 = 8 * S * K := Real.sq_sqrt (by positivity)
  have ha0 : 0 ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) := dist_nonneg
  have core_arithmetic_exists_lem_828 : 0 ≤ dist y z := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.primeDef_126 P y) (w.A.primeDef_126 P z) + s := by
    nlinarith [mul_nonneg ha0 hs0]
  have := dist_triangle4 x y z x'
  rw [dist_comm x y] at this
  linarith

theorem core_arithmetic_le_of_prime_lem_46 (P : Nat.Primes) (x x' : w.A.M.F) : dist (w.A.primeDef_126 P x) (w.A.primeDef_126 P x') ≤ dist x x' := by
  exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P x x'

theorem ConvexMeasureNs14.mono {x : w.A.M.F} {R R' B B' e e' : ℝ} (h : w.ConvexMeasureNs14 x R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.ConvexMeasureNs14 x R' B' e' := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy.mono hR hB, hd.trans he⟩

theorem ConvexMeasureNs14.convex_measure_prop_lem_1040 {x x' : w.A.M.F} {R B e r : ℝ} (h : w.ConvexMeasureNs14 x R B e) (hx : dist x x' ≤ r) :
    w.ConvexMeasureNs14 x' R B (e + r) := by
  obtain ⟨y, hy, hd⟩ := h
  exact ⟨y, hy, (dist_triangle y x x').trans (by linarith)⟩

end CombinatoricsGraphNs232

end AnalyticZeroFree
