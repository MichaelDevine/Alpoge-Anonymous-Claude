module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart34
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart52
import Proofs.MatrixLinear.MatrixLinearNs370PolyExists16
import Proofs.ConvexMeasure.MatrixLinearNs370CardZmodEqPart3
import Proofs.MatrixLinear.ConvexMeasureNs1874ActionConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs830
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1594 (MatrixLinearNs2728 p) M} {b : ConvexMeasureNs1594 (MatrixLinearNs2728 p) N}
open ConvexMeasureNs34 ConvexMeasureNs1730 ConvexMeasureNs1874

section ArtinGaloisNs2320
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X G : ConvexMeasureNs34 a}
theorem convex_measure_eq_lem_4388 (X : ConvexMeasureNs34 a) : ConvexMeasureFlatNs4 (X.f 0) (X.h 0) (X.f 1) (X.h 1) :=
  ⟨X.matrix_linear_eq_lem_3368, ConvexMeasureNs1874.core_arithmetic_eq_lem_16966 X 1, ConvexMeasureNs1730.abs_eq_lem_738 X 1, ConvexMeasureNs1730.abs_eq_lem_248 X 1⟩
theorem abs_eq_lem_776 (h : ConvexMeasureNs92 G X) (i : ℕ) : X.IsMatrixLinearEqPred1266 0 (G.f i) ∧ X.IsMatrixLinearEqPred1266 0 (G.h i) := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact ⟨h.1, h.2.1⟩
  exact ⟨h.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 0) (by simp) (matrix_linear_ne_zero_lem i) (.inl (by simp; omega)),
    h.matrix_linear_prop_of_zmod_lem_30 (convex_measure_eq_lem_5268 0) (by simp) (convex_measure_eq_lem_5268 i) (.inl (by simp; omega))⟩
theorem convex_measure_le_lem_1322 (h : ConvexMeasureNs92 G X) : X.IsMatrixLinearEqPred1266 0 G.V ∧ X.IsMatrixLinearEqPred1266 0 G.V' :=
  ⟨X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (abs_eq_lem_776 h 0).1 (abs_eq_lem_776 h 1).1,
    X.matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (abs_eq_lem_776 h 0).2 (abs_eq_lem_776 h 1).2⟩
theorem convex_measure_le_lem_3622 (G : ConvexMeasureNs34 a) (y : M.F) :
    defect (G.f 1) (G.h 1) y ≤ defect (G.f 0) (G.h 0) y + defect G.V G.V' y := by
  rw [defect, defect, defect, ConvexMeasureNs1730.convex_measure_eq_lem_2672, ConvexMeasureNs1730.convex_measure_eq_zero_lem_640]
  linarith [convex_measure_le_lem_3684 y (G.h 0) G.V, convex_measure_le_lem_3684 y (G.f 0) G.V']
theorem convex_measure_eq_lem_5902 {d : ConvexMeasureNs552 a b} {X' : ConvexMeasureNs34 b} (h : d.CoreArithmeticNs3616 X X') :
    d.convexMeasureDef_370 X.V = X'.V ∧ d.convexMeasureDef_370 X.V' = X'.V' := by
  have hf i : d.toConvexMeasureNs2184.convexMeasureDef_370 (X.f i) = X'.f i := (h.F (matrix_linear_ne_zero_lem i)).symm
  have hh i : d.toConvexMeasureNs2184.convexMeasureDef_370 (X.h i) = X'.h i := (h.H (convex_measure_eq_lem_5268 i)).symm
  refine ⟨(convex_measure_eq_lem_5672 _ ?_).trans ?_, (convex_measure_eq_lem_5672 _ ?_).trans ?_⟩ <;>
    simp only [hf, hh, X.prop_fld_870, X'.prop_fld_870, X.prop_fld_784, X'.prop_fld_784, le_refl] <;> rfl

end ArtinGaloisNs2320

theorem convex_measure_le_lem_742 (X : ConvexMeasureNs34 a) (t : OnePoint K) :
    FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' ((zmodDef_148 X.convex_measure_eq_lem_6218).convex_measure_eq_lem_120 t) := by
  rw [convex_measure_eq_lem_5890]
  exact convex_measure_prop_lem_498 p (zmodZmodDef_272 p K) (zmodZmodDef_100 p X.convex_measure_eq_lem_6218) t X.matrix_linear_ne_zero_lem_712
    (convex_measure_mem_lem_248 (P := fun v => FilteredRingGrading.WittSubspacePointsNs4 X.V X.V' (zmodZmodDef_100 p X.convex_measure_eq_lem_6218 v)) fun s => by
      rw [sum_mem_of_zmod_lem_28]; exact (X.matrix_linear_eq_lem_12230.matrix_linear_prop_lem_852 s).1)

variable {X G : ConvexMeasureNs34 a} {ε : ℝ} {Φ : TensorLiouvilleUltraNs X ε}
theorem convex_measure_le_lem_40 {η η' : ℝ} {Z : M.F} (h : Φ.MatrixLinearProductsNs η Z) (le : η ≤ η') : Φ.MatrixLinearProductsNs η' Z := fun IsConvexMeasureExistsPred82 =>
  (sub_le_sub_left (mul_le_mul_of_nonneg_right le (convex_measure_eq_zero_lem_728 Z)) _).trans (h IsConvexMeasureExistsPred82)
theorem convex_measure_le_lem_1122 {η η' : ℝ} (h : Φ.CoreArithmeticNs50 η) (le : η ≤ η') : Φ.CoreArithmeticNs50 η' :=
  fun N φ hφ n n' hn hk =>
    (sub_le_sub_left (mul_le_mul_of_nonneg_right le (convex_measure_eq_zero_lem_728 n)) _).trans (h N φ hφ n n' hn hk)
theorem convex_measure_le_lem_2946 (Φ : TensorLiouvilleUltraNs X ε) : norm_integral_eq_of_measurable_lem Φ.H₀ ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + ε := by
  linarith [(abs_le.1 Φ.norm).2]
theorem convex_measure_le_lem_980 (Φ : TensorLiouvilleUltraNs X ε) : norm_integral_eq_of_measurable_lem Φ.b ≤ norm_integral_eq_of_measurable_lem Φ.H₀ := Φ.convex_measure_eq_lem_6174.convex_measure_eventually_lem_68
theorem convex_measure_le_lem_3514 (Φ : TensorLiouvilleUltraNs X ε) : norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ≤ norm_integral_eq_of_measurable_lem X.convexMeasureDef_654 + ε + (p + 1) / 2 * norm_integral_eq_of_measurable_lem (X.f 0) := by
  have det_eq_lem_342 : norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ≤ norm_integral_eq_of_measurable_lem Φ.b + norm_integral_eq_of_measurable_lem ((((p : ℝ≥0) + 1) / 2) • X.h 0) := by
    simpa [norm_integral_eq_of_measurable_lem, TensorLiouvilleUltraNs.matrixLinearDef_486] using convex_measure_eq_lem_7224 Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0) 0 0
  rw [convex_measure_eq_lem_6884, X.matrix_linear_eq_lem_3368.witt_subspace_eq_of_matrix_zmod_lem] at det_eq_lem_342
  push_cast at det_eq_lem_342
  linarith [convex_measure_le_lem_980 Φ, convex_measure_le_lem_2946 Φ]

section Pos
variable (hΦ : ∀ Z, Φ.MatrixLinearProductsNs 0 Z)
include hΦ
theorem convex_measure_le_lem_3484 {n n' : M.F} (hn : FilteredRingGrading.ConvexMeasureShiftNs n n') (h : X.IsMatrixLinearEqPred1266 0 n ∧ X.IsMatrixLinearEqPred1266 0 n')
    (star : ∀ s, FilteredRingGrading.WittSubspacePointsNs4 n n' (X.F (absZmodDef_34 s))) : defect n n' Φ.H₀ ≤ 0 := by
  have h₀ : ∑ s, (tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) n + tensorLiouvilleDef_126 (X.F (absZmodDef_34 s)) n') = 0 :=
    Finset.sum_eq_zero fun s _ => (hn.polynomial_rings_iff_lem_330 _).1 (star s)
  rw [Finset.sum_add_distrib] at h₀
  rw [defect]
  linarith [hΦ n h.1, hΦ n' h.2]
theorem convex_measure_le_lem_2476 (hc : ConvexMeasureNs92 X G) : defect (G.f 2) (G.h 2) Φ.H₀ ≤ 0 :=
  convex_measure_le_lem_3484 hΦ (ConvexMeasureNs1874.core_arithmetic_eq_lem_16966 G 2) (abs_eq_lem_776 hc.symm 2) fun s =>
    hc.matrix_linear_prop_of_zmod_lem_18 (convex_measure_eq_lem_5268 2) (by simp) (matrix_linear_ne_zero_of_zmod_lem_20 s) (.inl (by cases s <;> simp [absZmodDef_34]))
theorem convex_measure_le_lem_2810 (hc : ConvexMeasureNs92 X G) : defect G.V G.V' Φ.H₀ ≤ 0 :=
  convex_measure_le_lem_3484 hΦ G.matrix_linear_ne_zero_lem_712 (convex_measure_le_lem_1322 hc.symm) fun s => (hc.matrix_linear_prop_lem_852 s).2.1

end Pos

theorem convex_measure_prop_lem_1514 {Ψ : TensorLiouvilleUltraNs X.det_sum_exists_lem ε} (hΨ : ∀ Z, Ψ.MatrixLinearProductsNs 0 Z) (hc : ConvexMeasureNs92 X G) :
    G.IsMatrixLinearEqPred1266 0 (a.convexMeasureDef_370 (primeDef_232 p 0 1) Ψ.matrixLinearDef_486) := by
  have k := (Ψ.convex_measure_prop_lem_1568 hc.det_sum_exists_lem (convex_measure_le_lem_2476 hΨ hc.det_sum_exists_lem) 0).2
  simp only [ConvexMeasureNs34.IsMatrixLinearEqPred1266, zero_add, convex_measure_eq_lem_1302, convex_measure_eq_lem_6280] at k
  have k' := ConvexMeasureNs1874.convex_measure_exists_lem_260 a (primeDef_232 p 0 1) k
  rw [ConvexMeasureNs1730.zmod_ne_zero_lem_76, ConvexMeasureNs1730.convex_measure_eq_lem_3572, Equiv.swap_apply_right] at k'
  exact k'.symm

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs830
