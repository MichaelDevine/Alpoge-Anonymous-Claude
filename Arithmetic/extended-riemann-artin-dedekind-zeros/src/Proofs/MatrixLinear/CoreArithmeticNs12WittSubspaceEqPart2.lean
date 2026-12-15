module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs542

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem witt_subspace_eq_lem_3354 (g : MatrixLinearNs806 p m) (c : WittSubspaceNs46 p) (v : WittSubspaceAbstractNs p) : wittSubspaceDef_1040 g (c • v) = c • wittSubspaceDef_1040 g v := by
  unfold wittSubspaceDef_1040
  rw [Finsupp.sum_smul_index (h := fun l x => x • mvpolyPolyMvpolyDef_18 (g.1 (convexMeasureDef_40 l))) fun _ => zero_smul _ _, Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_smul _ _ _

theorem matrix_linear_eq_lem_1822 (g : MatrixLinearNs806 p m) (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (k : ℕ) : matrix_linear_eq_lem_120 g (mvpolyPolyDef_42 (convexMeasureDef_40 0) k) = mvpolyPolyDef_42 (convexMeasureDef_40 0) k := by
  rw [matrix_linear_eq_lem_4340, hg]

theorem matrix_linear_eq_lem_5680 (g : MatrixLinearNs806 p m) (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) : matrix_linear_eq_lem_120 g (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)) = coreArithmeticDef_62 (convexMeasureDef_40 0) := by
  rw [coreArithmeticDef_62, submodule_eq_lem_10, Set.image_singleton, hg]

theorem matrix_linear_prop_lem_1304 {g : MatrixLinearNs806 p m} (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hh : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) {N : CoreArithmeticNs3798 p m}
    (h : MatrixLinearNs2552 1 0 N) : MatrixLinearNs2552 1 0 (matrix_linear_eq_lem_120 g N) := by
  have IsSumEqZeroPred6 := h.matrix_linear_eq_lem_120 g
  have hyp_eq : hyp (g * 1) 0 = hyp 1 0 := by rw [← matrix_linear_iff_lem_60, hh]
  unfold MatrixLinearNs2552 at IsSumEqZeroPred6 ⊢
  rw [hyp_eq] at IsSumEqZeroPred6
  simp only [MatrixLinearNs370.matrix_linear_exists_lem, mul_one, hg] at IsSumEqZeroPred6
  exact IsSumEqZeroPred6

variable {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem matrix_linear_eq_lem_2908 (g : MatrixLinearNs806 p m) {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Φ : Ω.toCoreArithmeticNs170.Hom M.toCoreArithmeticNs170} (h : ConvexMeasureNs826.ConvexMeasureNs748 Φ) (x : Ω.F) :
    artin_galois_eq_lem_1890 h (X.a g • x) = artin_galois_eq_lem_1890 ((X.act.convex_measure_eq_lem_6806 g).comp h) x :=
  FilteredRingGrading.ext (funext fun _ => rfl)

theorem abs_prop_lem_20 {g : MatrixLinearNs806 p m} (hg : g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0) (hh : matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0) {y : Ω.F}
    (hy : X.Over {N | MatrixLinearNs2552 1 0 N} y) : X.Over {N | MatrixLinearNs2552 1 0 N} (X.a g • y) := fun M Φ h n hn => by
  rw [matrix_linear_eq_lem_2908]
  refine hy M _ _ n fun N hN => ?_
  rw [← matrix_linear_eq_lem_2908, X.matrix_linear_eq_lem_3236 g (MatrixLinearNs2552.abs_eq_lem_368 hN)]
  exact hn _ (matrix_linear_prop_lem_1304 hg hh hN)

end MatrixLinearNs542

open MatrixLinearNs542 in
theorem matrix_linear_eq_lem_9826 : MatrixLinearNs542 := by
  intro p _ m Ω κ X O g v j y core_arithmetic_eq_lem_15176 hg hh hy
  obtain ⟨abs_eq_zero_fld, law⟩ := hy
  refine ⟨abs_prop_lem_20 hg hh abs_eq_zero_fld, ?_⟩
  have off : ((p : WittSubspaceNs46 p) ^ (m + 1 - j) • v) 0 = 0 := by rw [Finsupp.smul_apply, core_arithmetic_eq_lem_15176, _root_.smul_zero]
  have matrixLinearDef_1552 := X.matrix_linear_eq_lem_3236 g (.inl (submodule_eq_lem_286 (convexMeasureDef_40 0) (m + 1 - j)))
  have IsSchemesCurvesNeZeroPred10 := X.matrix_linear_eq_lem_3236 g (.inl (Submodule.fg_span_singleton (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p m)))
  rw [matrix_linear_eq_lem_1822 g hg] at matrixLinearDef_1552
  rw [matrix_linear_eq_lem_5680 g hg] at IsSchemesCurvesNeZeroPred10
  rw [← witt_subspace_eq_lem_3354, ← O.move g _ off hg hh, ← matrixLinearDef_1552, ← IsSchemesCurvesNeZeroPred10, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, ← ConvexMeasureLatticeNs.convex_measure_eq_lem_5054, law]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
