module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.MatrixLinear.MatrixLinearNs1650LowPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650LatticeMatrixLinearExpansionPart2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90)

namespace CoreArithmeticNs3378

theorem core_arithmetic_le_lem_3692 {L : Type} [CoreArithmeticExtendNs4 L] {x y : FilteredRingGrading L} (h : MatrixLinearExpansionNs x y 0) : x = y := by
  ext a
  have h₁ := h.1 a
  have h₂ := h.2 a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end CoreArithmeticNs3378

theorem core_arithmetic_eq_lem_3026 : CoreArithmeticNs3378 := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k x y hk polynomial_rings_prop_lem_2038 h
  obtain ⟨o₁, prop_fld_1302, -, h_le_hyp_1852, h_step_hyp_10592⟩ := S.matrix_linear_exists_lem_466 (ι := ι) ok i (le_refl (m + 1))
  obtain ⟨o₂, val_fld_2618, -, h_eq_hyp_4378, -⟩ := S.matrix_linear_exists_lem_466 (ι := ι) ok i hk
  have line : ∀ j ≤ m + 1, S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (mvpolyPolyDef_42 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m) j) = S.G (artinGaloisDef_1432 U) (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) :=
    fun j hj => (S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _)).trans (S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 hj)
  have h_le_hyp_5400 : ∀ j ≤ m + 1, MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι i} (S.G (artinGaloisDef_1432 U) (m + 1) j (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m))) := by
    intro j hj
    have := ((S.convex_measure_le_lem_3974 ok.pf hj).eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 (ι := ι) (l := i))).on prime_eq_lem_96.ge
    simpa [MatrixLinearNs370.WittSubspaceNs122.ArtinGaloisNs2186, MatrixLinearNs370.WittSubspaceNs122.core_arithmetic_le_lem_6] using this
  have top : S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) = S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) :=
    (congrArg _ (matrix_linear_eq_lem_1652 _).symm).trans (line _ le_rfl)
  rw [top, line k hk] at h
  let n₁ : ConvexMeasureCellNs8 W.M := ⟨_, o₁, prop_fld_1302⟩
  let n₂ : ConvexMeasureCellNs8 W.M := ⟨_, o₂, val_fld_2618⟩
  obtain ⟨x₁, y₁⟩ := polynomial_rings_prop_lem_2038 n₁ (h_le_hyp_5400 _ le_rfl) h_le_hyp_1852
  obtain ⟨x₂, y₂⟩ := polynomial_rings_prop_lem_2038 n₂ (h_le_hyp_5400 _ hk) h_eq_hyp_4378
  have base : MatrixLinearExpansionNs (x ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) k (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i)))
      (y ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) k (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i : IsSubmoduleIffPred42 p m)) ⊞₂ S.G (artinGaloisDef_1432 U) (m + 1) (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 i))) 0 := by
    rw [h]
    exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ le_rfl
  have abs_le_lem_1434 := MatrixLinearExpansionNs.witt_subspace_prop_lem_2 prop_fld_1302 (prop_fld_1302.convex_measure_eq_lem_6714 x₁ (h_step_hyp_10592 k hk)) (prop_fld_1302.convex_measure_eq_lem_6714 y₁ (h_step_hyp_10592 k hk)) base
  exact CoreArithmeticNs3378.core_arithmetic_le_lem_3692 (abs_le_lem_1434.witt_subspace_prop_lem_2 val_fld_2618 x₂ y₂)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
