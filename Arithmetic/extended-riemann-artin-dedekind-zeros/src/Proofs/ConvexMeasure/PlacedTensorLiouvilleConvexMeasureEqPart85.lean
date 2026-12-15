module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace ConvexMeasureNs826
variable {R : Type} [CommRing R] {M N P : ConvexMeasureNs826.{u} R}
open CoreArithmeticNs3666
section h_step_hyp_36370
variable (φ : M.toCoreArithmeticNs170.Hom N.toCoreArithmeticNs170) (h : ∀ A : M.Sub Unit, matrixLinearDef_900 (M := N) (φ.app Unit A) = matrixLinearDef_900 A)
@[simp] theorem convex_measure_eq_lem_6416 (x : M.F) (a : ℝ) : (matrix_linear_prop_lem_2170 φ h x).step a = φ.app Unit (x.step a) := rfl
theorem convex_measure_eq_lem_3730 : Isometry (matrix_linear_prop_lem_2170 φ h) :=
  FilteredRingGrading.convex_measure_eq_lem_2924 _ h φ.matrix_linear_eq_lem_13016 φ.matrix_linear_eq_lem_1646
theorem convex_measure_eq_lem_1150 (x y : M.F) : matrix_linear_prop_lem_2170 φ h (x ⊞₂ y) = matrix_linear_prop_lem_2170 φ h x ⊞₂ matrix_linear_prop_lem_2170 φ h y :=
  FilteredRingGrading.abs_mem_lem_208 _ h _ φ.matrix_linear_eq_lem_1646 x y
theorem convex_measure_eq_zero_lem_1064 (t : ℝ≥0) (x : M.F) : matrix_linear_prop_lem_2170 φ h (t • x) = t • matrix_linear_prop_lem_2170 φ h x :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ h _ t x
theorem convex_measure_eq_zero_lem_734 : matrix_linear_prop_lem_2170 φ h 0 = 0 :=
  FilteredRingGrading.convex_measure_eq_zero_lem_252 _ h _
theorem convex_measure_eq_lem_7356 (x y : M.F) : tensorLiouvilleDef_126 (matrix_linear_prop_lem_2170 φ h x) (matrix_linear_prop_lem_2170 φ h y) = tensorLiouvilleDef_126 x y :=
  FilteredRingGrading.convex_measure_eq_lem_206 _ h _ φ.matrix_linear_eq_lem_1646 x y
theorem convex_measure_eq_lem_1608 (x : M.F) : (matrix_linear_prop_lem_2170 φ h x).schemes_curves_eq_lem_2 = x.schemes_curves_eq_lem_2 :=
  FilteredRingGrading.convex_measure_eq_lem_2496 _ h _ x
theorem convex_measure_eq_lem_4680 (A : ℝ≥0) (x : M.F) : matrix_linear_prop_lem_2170 φ h (x.convex_measure_le_lem_8 A) = (matrix_linear_prop_lem_2170 φ h x).convex_measure_le_lem_8 A :=
  FilteredRingGrading.convex_measure_eq_lem_3446 _ h _ A x
theorem convex_measure_eq_lem_2072 {x x' : M.F} (e : FilteredRingGrading.ConvexMeasureShiftNs x x') : FilteredRingGrading.ConvexMeasureShiftNs (matrix_linear_prop_lem_2170 φ h x) (matrix_linear_prop_lem_2170 φ h x') :=
  e.convex_measure_prop_lem_10 _ h _ <| (convex_measure_eq_lem_3730 φ h).dist_eq x x'
end h_step_hyp_36370

structure ConvexMeasureNs1594 (G : Type) [Group G] (M : ConvexMeasureNs826.{u} R) extends CoreArithmeticNs170.ConvexMeasureNs1594 G M.toCoreArithmeticNs170 where
  matrixLinearDef_900 : ∀ g ι [Fintype ι] (S : M.Sub ι), ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((hom g).app ι S) = ConvexMeasureNs826.matrixLinearDef_900 S
namespace ConvexMeasureNs1594
variable {G : Type} [Group G] (a : ConvexMeasureNs1594 G M)
theorem convex_measure_eq_lem_6806 (g : G) : ConvexMeasureNs748 (a.hom g) := a.matrixLinearDef_900 g
def convexMeasureDef_370 (g : G) (x : M.F) : M.F := matrix_linear_prop_lem_2170 (a.hom g) (a.matrixLinearDef_900 g Unit) x
@[simp] theorem convex_measure_eq_lem_1106 (g : G) (x : M.F) (c : ℝ) :
    (a.convexMeasureDef_370 g x).step c = (a.hom g).app Unit (x.step c) := rfl
theorem convex_measure_eq_lem_2502 (x : M.F) : a.convexMeasureDef_370 1 x = x :=
  FilteredRingGrading.ext <| funext fun _ => a.one Unit _
theorem convex_measure_eq_lem_3448 (g h : G) (x : M.F) : a.convexMeasureDef_370 (g * h) x = a.convexMeasureDef_370 g (a.convexMeasureDef_370 h x) :=
  FilteredRingGrading.ext <| funext fun _ => a.mul g h Unit _
@[reducible] def convexMeasureDef_44 : MulAction G M.F where
  smul := a.convexMeasureDef_370
  one_smul := a.convex_measure_eq_lem_2502
  mul_smul := a.convex_measure_eq_lem_3448
theorem core_arithmetic_eq_lem_24402 (g : G) (x y : M.F) : a.convexMeasureDef_370 g (x ⊞₂ y) = a.convexMeasureDef_370 g x ⊞₂ a.convexMeasureDef_370 g y :=
  convex_measure_eq_lem_1150 _ _ x y
theorem convex_measure_eq_zero_lem_500 (g : G) : a.convexMeasureDef_370 g 0 = 0 :=
  convex_measure_eq_zero_lem_734 _ _
def tensorLiouvilleDef_10 {H : Type} [Group H] (f : H →* G) : ConvexMeasureNs1594 H M := ⟨a.toConvexMeasureNs1594.tensorLiouvilleDef_10 f, fun h => a.matrixLinearDef_900 (f h)⟩
@[simp] theorem convex_measure_eq_lem_2836 {H : Type} [Group H] (f : H →* G) (h : H) (x : M.F) :
    (a.tensorLiouvilleDef_10 f).convexMeasureDef_370 h x = a.convexMeasureDef_370 (f h) x := rfl
end ConvexMeasureNs1594
end ConvexMeasureNs826

end PlacedTensorLiouville
