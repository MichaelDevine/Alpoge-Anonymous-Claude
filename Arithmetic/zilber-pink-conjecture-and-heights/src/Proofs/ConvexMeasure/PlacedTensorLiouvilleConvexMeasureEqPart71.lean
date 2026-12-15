module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNePart5
import Proofs.CoreArithmetic.CoreArithmeticNs926InjSurjStructPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixLinearIffPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearMatrix
import Proofs.MatrixLinear.PlacedTensorLiouvilleSubmoduleIff28Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M N : ConvexMeasureNs826.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
open CoreArithmeticNs3666
namespace ConvexMeasureNs2184
variable (d : ConvexMeasureNs2184 M N)
@[simp] theorem convex_measure_eq_lem_1106 (x : M.F) (a : ℝ) : (d.convexMeasureDef_370 x).step a = d.matrixLinearDef_1292 Unit (x.step a) := rfl
include d in
theorem mass_2 : N.mass_2 = M.mass_2 := by
  rw [ConvexMeasureNs826.mass_2, ConvexMeasureNs826.mass_2, ← d.convex_measure_eq_lem_4392 Unit, d.matrix_linear_eq_lem_8036]
theorem matrix_eq_lem_420 : d.matrixLinearDef_1292 ι ⊥ = ⊥ := by
  by_contra coeff_ne_zero_of_val_lem
  have hlt := tendsto_mono_exists_lem_2 (bot_lt_iff_ne_bot.2 coeff_ne_zero_of_val_lem)
  simp only [d.matrix_linear_eq_lem_8036, convex_measure_eq_zero_lem_754, lt_self_iff_false] at hlt
theorem convex_measure_eq_of_matrix_lem_86 [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : t * s = 1) (h' : s * t = 1) (A : M.Sub ι) : d.matrixLinearDef_1292 κ (A.map t) = (d.matrixLinearDef_1292 ι A).map t :=
  ConvexMeasureNs600.convex_measure_eq_of_matrix_lem_86 d h' A
theorem convex_measure_eq_lem_6510 {J : Type} [Fintype J] (A : J → M.Sub ι) :
    d.matrixLinearDef_1292 (ι × J) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 A) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun j => d.matrixLinearDef_1292 ι (A j) :=
  ConvexMeasureNs600.convex_measure_eq_lem_6510 d A
theorem convex_measure_le_lem_844 : LipschitzWith 1 d.convexMeasureDef_370 :=
  FilteredRingGrading.convex_measure_eq_lem_5148 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit)
theorem convex_measure_iff_lem_230 (x y : M.F) : tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) :=
  (FilteredRingGrading.convex_measure_le_lem_168 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) x y).1
theorem convex_measure_eq_lem_6048 (x : M.F) : norm_integral_eq_of_measurable_lem (d.convexMeasureDef_370 x) = norm_integral_eq_of_measurable_lem x :=
  (FilteredRingGrading.convex_measure_le_lem_168 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) x x).2
theorem convex_measure_eq_lem_4110 (x : M.F) : (d.convexMeasureDef_370 x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 :=
  FilteredRingGrading.convex_measure_eq_lem_2496 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) x
theorem convex_measure_eq_lem_242 (x : M.F) : (d.convexMeasureDef_370 x).integrable_integral_eq_of_tendsto_lem = x.integrable_integral_eq_of_tendsto_lem :=
  FilteredRingGrading.convex_measure_eq_lem_2214 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) x
theorem core_arithmetic_eq_lem_14476 (t : ℝ≥0) (x : M.F) : d.convexMeasureDef_370 (t • x) = t • d.convexMeasureDef_370 x :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1044 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) t x
theorem convex_measure_eq_zero_lem_500 : d.convexMeasureDef_370 0 = 0 :=
  FilteredRingGrading.convex_measure_eq_zero_lem_252 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit)
theorem core_arithmetic_eq_lem_24402 {x y : M.F} (h : tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y) = tensorLiouvilleDef_126 x y) :
    d.convexMeasureDef_370 (x ⊞₂ y) = d.convexMeasureDef_370 x ⊞₂ d.convexMeasureDef_370 y :=
  FilteredRingGrading.convex_measure_eq_lem_5756 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) x y h
theorem convex_measure_prop_lem_1818 {x x' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs x x') (e : dist (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') = dist x x') :
    FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 x') :=
  FilteredRingGrading.ConvexMeasureShiftNs.convex_measure_prop_lem_10 (d.matrixLinearDef_1292 Unit) (d.matrix_linear_eq_lem_8036 Unit) (d.convex_measure_eq_lem_4392 Unit) h e
end ConvexMeasureNs2184

namespace ConvexMeasureClassesNs
variable (C : M.ConvexMeasureClassesNs)
theorem submodule_le_of_witt_mvpoly_lem (j : Fin C.n) : C.c j.succ ≤ C.c j.castSucc :=
  ConvexMeasureNs600.submodule_le_of_witt_mvpoly_lem C j
theorem matrix_linear_eq_lem_11376 (S T : M.Sub ι) : matrixLinearDef_900 (C.convexMeasureDef_832 ι S ⊓ C.convexMeasureDef_832 ι T) =
    ∑ j, matrixLinearDef_900 (convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) ι S ⊓ convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) ι T) :=
  ConvexMeasureNs600.matrix_linear_eq_lem_11376 C S T
theorem convex_measure_eq_lem_6078 : ∃ φ : (ConvexMeasureNs826.coreArithmeticDef_34 fun j => M.sumDef_48 _ _ (C.submodule_le_of_witt_mvpoly_lem j)).toCoreArithmeticNs170.Hom C.matrixLinearDef_1292.toCoreArithmeticNs170,
    ConvexMeasureNs748 φ ∧ ∀ ι [Fintype ι] (S : M.Sub ι),
      φ.app ι (CoreArithmeticNs170.IsSubmoduleIffPred52 fun j => convexMeasureDef_906 (C.submodule_le_of_witt_mvpoly_lem j) ι S) = C.convexMeasureDef_832 ι S :=
  ConvexMeasureNs600.convex_measure_eq_lem_6078 C
theorem convex_measure_eq_lem_5202 {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
    (h : ∀ g j, (a.hom g).app Unit (C.c j) = C.c j) :
    ∃ b : ConvexMeasureNs1594 G C.matrixLinearDef_1292, C.core_arithmetic_le_of_poly_lem_2.IsConvexMeasureLePred124 a b ∧
      ∀ g ι [Fintype ι] S, CoreArithmeticNs3872.lift ((b.hom g).app ι S) = (a.hom g).app _ (CoreArithmeticNs3872.lift S) :=
  ConvexMeasureNs600.convex_measure_eq_lem_5202 C a h
theorem convex_measure_prop_lem_1028 {n n' : M.F} (h : FilteredRingGrading.ConvexMeasureShiftNs n n') (hc : ∀ j, FilteredRingGrading.ConvexMeasureShiftNs2 n n' (C.c j)) :
    FilteredRingGrading.ConvexMeasureShiftNs (C.convex_measure_eq_lem_2172 n) (C.convex_measure_eq_lem_2172 n') :=
  ConvexMeasureNs600.convex_measure_prop_lem_1028 C h hc
end ConvexMeasureClassesNs

section h_step_hyp_4948
variable {b a : M.Sub Unit} (h : b ≤ a)
open CoreArithmeticNs926
@[simp] theorem surj_eq_lem_20 (x : M.F) (c : ℝ) : (convexMeasureDef_446 h x).step c = convexMeasureDef_906 h Unit (x.step c) := rfl
theorem surj_iff_lem_30 : Function.Surjective (convexMeasureDef_906 h ι) :=
  fun T => ⟨InjSurjStruct T, core_arithmetic_eq_lem_15070 T⟩
theorem convex_measure_iff_lem_56 {S T : M.Sub ι} :
    convexMeasureDef_906 h ι S ≤ convexMeasureDef_906 h ι T ↔ S ⊓ a.pow ι ≤ T ⊓ a.pow ι ⊔ b.pow ι := by
  rw [← inj_iff_lem_4, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930]
  exact ⟨fun l => le_sup_left.trans l, fun l => sup_le l le_sup_right⟩
theorem convex_measure_eq_lem_7474 {S T : M.Sub ι} (hT : b.pow ι ≤ T) :
    convexMeasureDef_906 h ι (S ⊓ T) = convexMeasureDef_906 h ι S ⊓ convexMeasureDef_906 h ι T := by
  have hb : b.pow ι ≤ T ⊓ a.pow ι := le_inf hT (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 h)
  apply inj_eq_lem_16
  rw [core_arithmetic_eq_lem_19672, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, sup_eq_left.2 hb,
    inf_inf_distrib_right, sup_comm _ (b.pow ι), sup_comm _ (b.pow ι), sup_inf_assoc_of_le _ hb]
theorem convex_measure_eq_lem_3156 {S T : M.Sub ι} (hT : T ≤ a.pow ι) :
    convexMeasureDef_906 h ι (S ⊔ T) = convexMeasureDef_906 h ι S ⊔ convexMeasureDef_906 h ι T := by
  apply inj_eq_lem_16
  rw [matrix_eq_lem_2522, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, inf_eq_left.2 hT, sup_comm S T,
    sup_inf_assoc_of_le S hT, sup_comm T, sup_sup_distrib_right]
theorem matrix_le_lem_256 (t : Matrix κ ι R) (S : M.Sub ι) :
    (convexMeasureDef_906 h ι S).map t ≤ convexMeasureDef_906 h κ (S.map t) := by
  rw [← inj_iff_lem_4, core_arithmetic_eq_of_matrix_lem_280, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact sup_le (sup_le (le_sup_of_le_left (le_inf (CoreArithmeticNs170.Sub.matrix_le_lem_6 t inf_le_left)
    ((CoreArithmeticNs170.Sub.matrix_le_lem_6 t inf_le_right).trans (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 t a))))
    (le_sup_of_le_right (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 t b))) le_sup_right
theorem convex_measure_eq_of_matrix_lem_30 (t : Matrix κ ι R) {S : M.Sub ι} (hS : S ≤ a.pow ι) :
    convexMeasureDef_906 h κ (S.map t) = (convexMeasureDef_906 h ι S).map t := by
  refine le_antisymm ?_ (matrix_le_lem_256 h t S)
  rw [← inj_iff_lem_4, core_arithmetic_eq_of_matrix_lem_280, core_arithmetic_eq_lem_16930, core_arithmetic_eq_lem_16930, inf_eq_left.2 hS]
  exact sup_le_sup_right (inf_le_left.trans (CoreArithmeticNs170.Sub.matrix_le_lem_6 t le_sup_left)) _
theorem convex_measure_le_lem_3232 (x y : M.F) : haveI : Fact (b ≤ a) := ⟨h⟩
    FilteredRingGrading.complex_analytic_eq_lem_698 (convexMeasureDef_446 h x) (convexMeasureDef_446 h y) = FilteredRingGrading.complex_analytic_eq_lem_698 (FilteredRingGrading.tensor_liouville_le_lem_2 b a x) (FilteredRingGrading.tensor_liouville_le_lem_2 b a y) := by
  have : Fact (b ≤ a) := ⟨h⟩
  rw [core_arithmetic_eq_lem_24488, core_arithmetic_eq_lem_24488]
  exact FilteredRingGrading.convex_measure_eq_lem_3946 _ _ _ (fun c e => (coreArithmeticDef_1874 h).map_inf c e) _ _
theorem convex_measure_eq_lem_6018 : LipschitzWith 1 (convexMeasureDef_446 h) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [convexMeasureDef_446] using FilteredRingGrading.convex_measure_le_lem_1036 (convexMeasureDef_906 h Unit) 1 (convex_measure_le_lem_4124 h) (convex_measure_eq_lem_5424 h Unit)
      (convex_measure_eq_lem_3434 h Unit) x y
end h_step_hyp_4948
end ConvexMeasureNs826

end PlacedTensorLiouville
