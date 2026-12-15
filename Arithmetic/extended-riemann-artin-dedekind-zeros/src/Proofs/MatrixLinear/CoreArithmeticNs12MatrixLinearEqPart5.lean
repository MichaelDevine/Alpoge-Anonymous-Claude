module

public import Proofs.WittSubspace.CoreArithmeticNs12WittSubspaceStruct130Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

namespace MatrixLinearNs2422

variable {p m : ℕ}

theorem matrix_linear_eq_lem_8444 {g : MatrixLinearNs806 p m} {i : ℕ} {a : IsSubmoduleIffPred42 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsCoreArithmeticEqPred504 g i) :
    g.1 a = a := by
  conv_lhs => rw [← Finsupp.sum_single a]
  rw [map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single a]
  refine Finsupp.sum_congr fun l hl => ?_
  have h_ne_zero_hyp_608 : l ≠ 0 := fun e => Finsupp.mem_support_iff.1 hl (e ▸ h0)
  have hli : l ≠ i := fun e => Finsupp.mem_support_iff.1 hl (e ▸ hi)
  have hs : Finsupp.single l (a l) = a l • convexMeasureDef_40 (p := p) (j := m) l := by simp [convexMeasureDef_40]
  rw [hs, map_smul, hg l, Equiv.swap_apply_of_ne_of_ne h_ne_zero_hyp_608 hli]

theorem matrix_linear_eq_lem_4340 {g : MatrixLinearNs806 p m} {i : ℕ} {a : IsSubmoduleIffPred42 p m} (h0 : a 0 = 0) (hi : a i = 0) (hg : IsCoreArithmeticEqPred504 g i) (j : ℕ) :
    matrix_linear_eq_lem_120 g (mvpolyPolyDef_42 a j) = mvpolyPolyDef_42 a j := by
  rw [matrix_linear_eq_lem_120, mvpolyPolyDef_42, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, map_smul, matrix_linear_eq_lem_8444 h0 hi hg]

end MatrixLinearNs2422

theorem matrix_linear_eq_lem_4344 : MatrixLinearNs2422 := by
  intro p _ m Ω κ X g i a j h0 hi hg
  rw [X.matrix_linear_eq_lem_3236 g (Or.inl (submodule_eq_lem_286 a j)), MatrixLinearNs2422.matrix_linear_eq_lem_4340 h0 hi hg]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
