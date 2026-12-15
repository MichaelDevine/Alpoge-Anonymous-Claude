module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExact
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart30
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart38

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

private theorem sum_le_lem_470 (x y : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) (T : Finset K) :
    ConvexMeasureNs1758.matrix_linear_le_lem_12 (x ⊔ y) + ConvexMeasureNs1758.matrix_linear_le_lem_12 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (ConvexMeasureNs1758.ev (s : OnePoint K) x ⊓ ConvexMeasureNs1758.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ ConvexMeasureNs1758.matrix_linear_le_lem_12 x + ConvexMeasureNs1758.matrix_linear_le_lem_12 y := by
  have h := ConvexMeasureNs1758.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h

private def push (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170) (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
    BoundedLatticeHom (ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) (ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) where
  toFun := ConvexMeasureNs1758.hom φ hφ
  map_sup' := ConvexMeasureNs1758.convex_measure_eq_lem_4948 φ hφ
  map_inf' := ConvexMeasureNs1758.convex_measure_eq_lem_4958 φ hφ
  map_top' := ConvexMeasureNs1758.convex_measure_eq_lem_3114 φ hφ
  map_bot' := CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [ConvexMeasureNs1758.convex_measure_eq_lem_6240, CoreArithmeticExtendNs4.val_bot])

private theorem convex_measure_eq_lem_1268 (c : CoreArithmeticNs2430 M) (s : K) (a : ℝ) :
    ConvexMeasureNs1758.ev (s : OnePoint K) ((c.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0).step a) = (c.convex_measure_eq_lem_120 (s, 1)).step a := rfl

private theorem integral_le_lem_10 (c : CoreArithmeticNs2430 M) :
    ∫⁻ a, ConvexMeasureNs1758.matrix_linear_le_lem_12 ((c.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0).step a) ≤ ENNReal.ofReal c.matrix_linear_le_lem_12 := by
  obtain ⟨fin, le⟩ := c.convex_measure_le_lem_2638 (Λ := ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0
  rw [ConvexMeasureNs412.convex_measure_eq_lem_7286, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem convex_measure_eq_lem_2130 (s : OnePoint K) (U : M.Sub Unit) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) :
    ConvexMeasureNs1758.convex_measure_le_lem_46 s (FilteredRingGrading.propIndicator U) x = val (U ⊓ ConvexMeasureNs1758.ev s x) := by
  rw [ConvexMeasureNs1758.matrix_linear_eq_lem_6754 s (a := 0) (FilteredRingGrading.convex_measure_le_lem_3596 U le_rfl)
    (fun b hb => FilteredRingGrading.convex_measure_eq_lem_5914 U (by simpa using hb)), FilteredRingGrading.convex_measure_eq_lem_1918, inf_comm]
  rfl

private theorem sum_le_lem_980 {k : ℕ} (D : Data2 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = FilteredRingGrading.propIndicator (U v)) (hg : ∀ v, D.g v = matrixDef_26 (c v : OnePoint K)) {x : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M}
    (hx : ConvexMeasureNs1758.matrix_linear_le_lem_12 x ≠ ∞) : ∑ v, val (U v ⊓ ConvexMeasureNs1758.ev (c v : OnePoint K) x) - (ConvexMeasureNs1758.matrix_linear_le_lem_12 x).toReal ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator x) (D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.IsMatrixLePred24 ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 (nd v)) = 0 := fun v => by simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg, nd, matrixDef_26, IsConvexMeasureExistsPred2]
  have H := D.convex_measure_lt_lem_356 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.sum_le_lem_12 hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, convex_measure_eq_lem_2130] at h
  exact h

theorem convex_measure_nonempty_lem_8 {K : Type} [Field K] [Infinite K] (M : ConvexMeasureNs826.{0} K) (hM : M.mass_2 = 1) :
    Nonempty (ConvexMeasureNs832 M hM) :=
  ⟨{ S := ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M
     prop_fld_610 := ConvexMeasureNs1758.sum_mem_lem_2074.trans hM
     ev := fun s => ConvexMeasureNs1758.ev (s : OnePoint K)
     core_arithmetic_eq_lem_11058 := fun s => ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 (s : OnePoint K)
     scheme_eq_lem_162 := fun s => ConvexMeasureNs1758.convex_measure_eq_lem_468 (s : OnePoint K)
     IsAbelianHeightsLePred24 := ConvexMeasureNs1758.convexMeasureDef_782 _ M
     prop_fld_1636 := fun _ _ => rfl
     dg := ConvexMeasureNs1758.matrix_linear_le_lem_12
     convex_measure_eq_zero_lem_658 := ConvexMeasureNs1758.convex_measure_eq_zero_lem_658
     core_arithmetic_le_of_tendsto_lem_14 := ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_14
     drop := sum_le_lem_470
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), ConvexMeasureNs1758.convex_measure_eq_lem_6240 φ (hφ Unit), fun _ _ => rfl, ConvexMeasureNs1758.convex_measure_le_lem_2832 φ (hφ Unit)⟩
     hn := fun D => ⟨D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0, convex_measure_eq_lem_1268 D.matrixLinearDef_38, integral_le_lem_10 D.matrixLinearDef_38,
       fun U c hz hg _ hx => sum_le_lem_980 D U c hz hg hx⟩ }⟩

end PlacedTensorLiouville.MatrixLinearNs370
