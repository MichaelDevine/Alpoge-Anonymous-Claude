module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.MatrixLinear.MatrixLinearLatticeNsLatticeMatrixLinearLePart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650OverPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs2446

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} {X : MatrixLinearNs850 m Ω κ}

theorem abs_eq_lem_1440 {N : CoreArithmeticNs3798 p m} (h : MatrixLinearNs2552 1 0 N) : WittSubspaceNs908 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using MatrixLinearLatticeNs.supp_eq_lem_22 (N' := ⊥) le bot_le 1
  · have line : coreArithmeticDef_62 (convexMeasureDef_40 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ coreArithmeticDef_62 (convexMeasureDef_40 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (MatrixLinearLatticeNs.matrix_linear_eq_lem_11624 (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact MatrixLinearLatticeNs.supp_eq_lem_22 inf_le_left le_rfl 1

theorem matrix_linear_eq_of_abs_lem_10 {x : Ω.F} (hx : X.Over {N | MatrixLinearNs2552 1 0 N} x) : (X.matrixLinearDef_216 0).WittSubspacePointsNs4 x := by
  have polynomial_rings_prop_lem_2038 := hx Ω (CoreArithmeticNs170.Hom.polynomial_rings_eq_lem_6 Ω.toCoreArithmeticNs170) (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 Ω) (X.matrixLinearDef_216 0) fun N hN =>
    X.sum_mem_lem_1840 hN.abs_eq_lem_368 (abs_eq_lem_1440 hN)
  have statement_type_bridge : artin_galois_eq_lem_1890 (ConvexMeasureNs826.ConvexMeasureNs748.polynomial_rings_eq_lem_6 Ω) x = x := FilteredRingGrading.ext rfl
  rwa [statement_type_bridge] at polynomial_rings_prop_lem_2038

theorem matrix_linear_eq_lem_9316 (k : ℕ) : (X.matrixLinearDef_216 0).WittSubspacePointsNs4 (X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) k)) := by
  have IsMvpolyPolySuppLePred16 := MatrixLinearLatticeNs.supp_eq_lem_22 (p := p) (m := m) (N := ⊥) bot_le (MatrixLinearLatticeNs.submodule_disjoint_le_lem_2 (convexMeasureDef_40 0) k) 1
  rw [bot_sup_eq] at IsMvpolyPolySuppLePred16
  exact X.sum_mem_lem_1840 (.inl (submodule_eq_lem_286 _ _)) IsMvpolyPolySuppLePred16

end MatrixLinearNs2446

open MatrixLinearNs2446 in
theorem matrix_linear_eq_lem_4322 : MatrixLinearNs2446 := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : FilteredRingGrading.ConvexMeasureShiftNs (X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) (X.matrixLinearDef_216 0).deriv_norm_integral_le_lem_2 := X.matrix_linear_eq_lem_11110 0 ▸ (X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368
  have prop_fld_936 := (X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (matrix_linear_eq_of_abs_lem_10 hx) (matrix_linear_eq_lem_9316 k)
  have prop_fld_1750 := (X.matrixLinearDef_216 0).matrix_linear_eq_lem_3368.convex_measure_eq_lem_6714 (matrix_linear_eq_of_abs_lem_10 hy) (matrix_linear_eq_lem_9316 k)
  rw [X.matrix_linear_eq_lem_11110 0] at prop_fld_936 prop_fld_1750
  have sum_ne_zero_of_abs_lem := h.witt_subspace_prop_lem_2 hz prop_fld_936 prop_fld_1750
  have sup : (⊥ : CoreArithmeticNs3798 p m) ⊔ mvpolyPolyDef_42 (MatrixLinearNs370.matrix_linear_exists_lem 1 0) k = mvpolyPolyDef_42 (convexMeasureDef_40 0) k := bot_sup_eq _
  rw [← sup] at sum_ne_zero_of_abs_lem
  have h_submodule_eq_zero_hyp := MatrixLinearNs850.matrix_linear_prop_lem_444 (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy sum_ne_zero_of_abs_lem
  simpa [X.witt_subspace_eq_of_mvpoly_poly_lem_350.bot, convex_measure_eq_lem_2852] using h_submodule_eq_zero_hyp

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
