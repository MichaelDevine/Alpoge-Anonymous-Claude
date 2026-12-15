module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville92Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticLePart4
import Proofs.ConvexMeasure.CoreArithmeticNs1340ConvexMeasure382Part2
import Proofs.CoreArithmetic.CoreArithmeticNs726CoreArithmeticNePart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem core_arithmetic_prop_of_sum_lem_148 (F : Flat) {T : ConvexMeasureNs1988 B Z W V X} {y : V → EuclideanPlaneR2} (h0 : T ≠ 0)
    (hy : 0 < Flat.PolynomialRingsNs1990 y) {D : ConvexMeasureNs2180 B} {ε γ₀ : ℝ} (hD : D.CoreArithmeticNs3170 ε γ₀) (hγ : 0 < γ₀)
    (hR : ∀ b, D.mvpoly_poly_val_exists_lem b ⊆ tensorLiouvilleDef_92 y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (integralDef_36 (D.mvpoly_poly_val_exists_lem b) - integralDef_36 (D.IsAbsSumLePred12 t b)) ≤
        MatrixLinearNs1182 F T y fun b => convexHull ℝ (D.IsAbsSumLePred12 t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : CoreArithmeticNs3194 D (Fin N → Z) (Fin N → W), t.coreArithmeticDef_350 (T.tensorPower N) ≠ 0 ∧
      (∀ i, κ * N * D.sumDef_326 i ≤ t.matrixLinearDef_886 i) ∧
      ∑ b, t.core_arithmetic_eq_lem_36 b + N * (e₀ - ε') ≤
        F.val (core_arithmetic_eq_lem_4396 (t.coreArithmeticDef_350 (T.tensorPower N)) (D.coreArithmeticDef_1124 y)) := by
  obtain ⟨n, hn, t, hact, polynomial_rings_eq_lem_5442, zmodDef_48⟩ := CoreArithmeticNs1340.convex_measure_ne_zero_lem_116 F (T := T.tensorPower q)
    (CoreArithmeticNs726.core_arithmetic_ne_zero_lem_650 h0 q) hy hD hγ hR (κ := q * κ) (e₀ := q * e₀)
    (mul_nonneg q.cast_nonneg hκ) (fun t ψ hA => by
      rw [ψ.pow]
      simp only [CoreArithmeticNs1340.sumDef_404]
      linarith [mul_le_mul_of_nonneg_left
        ((h (fun j => t j) fun j => (t j).2).trans (tensor_liouville_le_lem_256 F hA)) q.cast_nonneg])
    (mul_pos (Nat.cast_pos.2 hq) hε')
  obtain ⟨t', h_step_hyp_54020, h_le_hyp_10248, hres⟩ := CoreArithmeticNs1340.core_arithmetic_eq_lem_13362 t
    ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z)))
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    fun z w x => CoreArithmeticNs1340.matrix_le_lem_48 T n q z w x
  refine ⟨n * q, Nat.mul_pos hn hq, dvd_mul_left q n, t', TensorRestricts.matrix_linear_ne_zero_lem_18 hres hact,
    fun i => by rw [h_le_hyp_10248]; push_cast; linarith [polynomial_rings_eq_lem_5442 i], ?_⟩
  simp only [h_step_hyp_54020]
  push_cast
  linarith [F.toLogPlacedTensorCost.tensor_liouville_le_lem_2 hres (D.coreArithmeticDef_1124 y)]

end PlacedTensorLiouville.LiouvilleMeasureExtraction
