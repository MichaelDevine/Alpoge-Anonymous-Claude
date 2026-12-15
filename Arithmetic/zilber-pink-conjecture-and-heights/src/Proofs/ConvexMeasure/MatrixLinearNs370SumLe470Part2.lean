module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExactPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart61
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 ConvexMeasureNs2026

variable {K : Type} [Field K] [Infinite K] {M : ConvexMeasureNs826.{0} K}

private theorem sum_le_lem_470 (x y : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) (T : Finset K) :
    ConvexMeasureNs1758.matrix_linear_le_lem_12 (x ⊔ y) + ConvexMeasureNs1758.matrix_linear_le_lem_12 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (ConvexMeasureNs1758.ev (s : OnePoint K) x ⊓ ConvexMeasureNs1758.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      ConvexMeasureNs1758.matrix_linear_le_lem_12 x + ConvexMeasureNs1758.matrix_linear_le_lem_12 y := by
  have h := ConvexMeasureNs1758.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170)
    (hφ : ∀ A : M.Sub Unit, ConvexMeasureNs826.matrixLinearDef_900 (M := M) (φ.app Unit A) = ConvexMeasureNs826.matrixLinearDef_900 A) :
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
  simp only [ConvexMeasureNs412.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem convex_measure_eq_lem_2130 (s : OnePoint K) (U : M.Sub Unit) (x : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M) :
    ConvexMeasureNs1758.convex_measure_le_lem_46 s (FilteredRingGrading.propIndicator U) x = val (U ⊓ ConvexMeasureNs1758.ev s x) := by
  rw [ConvexMeasureNs1758.matrix_linear_eq_lem_6754 s (a := 0) (FilteredRingGrading.convex_measure_le_lem_3596 U le_rfl)
    (fun b hb => FilteredRingGrading.convex_measure_eq_lem_5914 U (by linarith)), FilteredRingGrading.convex_measure_eq_lem_1918]
  exact congrArg val (inf_comm _ _)

private theorem sum_le_lem_980 {k : ℕ} (D : Data2 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = FilteredRingGrading.propIndicator (U v)) (hg : ∀ v, D.g v = matrixDef_26 (c v : OnePoint K))
    {x : ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M} (hx : ConvexMeasureNs1758.matrix_linear_le_lem_12 x ≠ ∞) :
    ∑ v, val (U v ⊓ ConvexMeasureNs1758.ev (c v : OnePoint K) x) - (ConvexMeasureNs1758.matrix_linear_le_lem_12 x).toReal ≤
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator x) (D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra coeff_ne_zero_of_val_lem
    exact D.IsMatrixLePred24 coeff_ne_zero_of_val_lem (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = FilteredRingGrading.propIndicator (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.convex_measure_lt_lem_356 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, hg]; exact (matrix_linear_iff_lem_114 _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).sum_le_lem_12 hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, convex_measure_eq_lem_2130] using h

theorem convex_measure_nonempty_lem_8 {K : Type} [Field K] [Infinite K] (M : ConvexMeasureNs826.{0} K) (hM : M.mass_2 = 1) :
    Nonempty (ConvexMeasureNs832 M hM) :=
  ⟨{ S := ConvexMeasureNs1758 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M, prop_fld_610 := ConvexMeasureNs1758.sum_mem_lem_2074.trans hM
     ev := fun s => ConvexMeasureNs1758.ev (s : OnePoint K)
     core_arithmetic_eq_lem_11058 := fun s => ConvexMeasureNs1758.core_arithmetic_eq_lem_11058 (s : OnePoint K)
     scheme_eq_lem_162 := fun s => ConvexMeasureNs1758.convex_measure_eq_lem_468 (s : OnePoint K)
     IsAbelianHeightsLePred24 := ConvexMeasureNs1758.convexMeasureDef_782 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) M
     prop_fld_1636 := fun _ _ => rfl
     dg := ConvexMeasureNs1758.matrix_linear_le_lem_12
     convex_measure_eq_zero_lem_658 := fun U => ConvexMeasureNs1758.convex_measure_eq_zero_lem_658 U
     core_arithmetic_le_of_tendsto_lem_14 := ConvexMeasureNs1758.core_arithmetic_le_of_tendsto_lem_14
     drop := sum_le_lem_470
     push := fun φ hφ => ⟨push φ (hφ Unit), ConvexMeasureNs1758.convex_measure_eq_lem_6240 φ (hφ Unit), fun _ _ => rfl,
       ConvexMeasureNs1758.convex_measure_le_lem_2832 φ (hφ Unit)⟩
     hn := fun D => ⟨D.matrixLinearDef_38.convexMeasureDef_74 (ConvexMeasureNs412.mvpoly_poly_eq_lem K) 0, fun s a => convex_measure_eq_lem_1268 _ s a, integral_le_lem_10 _,
       fun U c hz hg _ hx => sum_le_lem_980 D U c hz hg hx⟩ }⟩

end PlacedTensorLiouville.MatrixLinearNs370
