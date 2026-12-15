module

public import Proofs.CoreArithmetic.CoreArithmeticNs12MatrixLinearNs2168Part2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphSwapNsCombinatoricsGraphStruct16Part2
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962CombinatoricsGraphIff
public import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIffPart2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs2404

theorem matrix_linear_eventually_of_zmod_lem (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset CombinatoricsGraphNs16) :
    ∃ i ∉ L, IsCoreArithmeticIffPred60 p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => IsCoreArithmeticIffPred60 p m ι l) ⁻¹' (I : Set CombinatoricsGraphNs16)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (CoreArithmeticNs962.core_arithmetic_iff_lem_1022.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem core_arithmetic_eq_of_disjoint_lem_10 {Γ : Type} {h : convexMeasureDef_312} {I J : Finset CombinatoricsGraphNs16} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : DependsOn Z (J : Set CombinatoricsGraphNs16)) : convex_measure_eq_lem_1760 h Z = Z := by
  have symm := (ConvexMeasureNs182.combinatorics_graph_iff_lem_340.1 (CombinatoricsGraphSwapNs.combinatorics_graph_prop_lem_1578 hI)).1
  refine funext fun ω => IsConvexMeasureExistsPred82 fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end CoreArithmeticNs2404

open CoreArithmeticNs2404 in
theorem core_arithmetic_eq_lem_6300 : CoreArithmeticNs2404 := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, h_le_hyp_14560, h_mem_hyp_3908⟩ := matrix_linear_eventually_of_zmod_lem p m ι L I
  have hd : Disjoint {IsCoreArithmeticIffPred60 p m ι i} I := Finset.disjoint_singleton_left.2 h_mem_hyp_3908
  refine ⟨i, h_le_hyp_14560, core_arithmetic_eq_of_disjoint_lem_10 hI hd (prime_eq_zero_lem_4 (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
