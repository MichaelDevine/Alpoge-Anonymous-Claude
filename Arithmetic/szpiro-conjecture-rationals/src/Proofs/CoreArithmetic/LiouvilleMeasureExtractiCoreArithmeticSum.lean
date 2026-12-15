module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville92
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLePart2
import Proofs.ConvexMeasure.CoreArithmeticNs1340ConvexMeasure382

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem core_arithmetic_prop_of_sum_lem_148 (F : Flat) {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2} (h0 : T ≠ 0) (hy : 0 < Flat.PolynomialRingsNs1990 y)
    {D : ConvexMeasureNs2180 B} {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (hγ : 0 < γ₀) (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) {κ e₀ : ℝ}
    (hκ : 0 ≤ κ) (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤ MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.IsAbsSumLePred12 t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : CoreArithmeticNs3194 D (Fin N → Z) (Fin N → W), t.coreArithmeticDef_350 (T.tensorPower N) ≠ 0 ∧
      (∀ i, κ * N * D.sumDef_326 i ≤ t.matrixLinearDef_886 i) ∧
      ∑ b, t.core_arithmetic_eq_lem_36 b + N * (e₀ - ε') ≤ F.val (core_arithmetic_eq_lem_4396 (t.coreArithmeticDef_350 (T.tensorPower N)) (D.coreArithmeticDef_1124 y)) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n, hn, t, coeff_ne_zero_of_val_lem, hs, core_arithmetic_eq_lem_15176⟩ := CoreArithmeticNs1340.convex_measure_ne_zero_lem_116 F (CoreArithmeticNs1340.convex_measure_ne_zero_lem_32 h0 q) hy hD hγ hR
    (κ := q * κ) (e₀ := q * e₀) (by positivity) (fun t ψ hψ => by
      rw [ψ.pow, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h _ fun j => (t j).2).trans (tensor_liouville_le_lem_256 F hψ)) hq'.le) (mul_pos hq' hε')
  obtain ⟨t', h1, h2, hres⟩ := CoreArithmeticNs1340.core_arithmetic_eq_lem_13362 t (S := (T.tensorPower q).tensorPower n) (T := T.tensorPower (n * q)) _
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) (CoreArithmeticNs1340.matrix_le_lem_48 T n q)
  refine ⟨n * q, mul_pos hn hq, dvd_mul_left q n, t', hres.matrix_linear_ne_zero_lem_18 coeff_ne_zero_of_val_lem, fun i => ?_, ?_⟩
  · rw [h2]
    refine le_trans (le_of_eq ?_) (hs i)
    push_cast
    ring
  · refine le_trans (le_of_eq ?_) (core_arithmetic_eq_lem_15176.trans (F.toLogPlacedTensorCost.tensor_liouville_le_lem_2 hres _))
    simp only [h1]
    push_cast
    ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction
