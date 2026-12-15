module

public import Proofs.WittSubspace.Frames2WittSubspaceNs1136Part2
public import Proofs.WittSubspace.Frames2WittSubspaceEqPart4

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open ArtinDedekindLSeries.WittSubspaceNs408

theorem core_arithmetic_prop_lem_110 (mul : WittSubspaceNs1136) (congr : WittSubspaceNs646) (absMeasurableDef : IsMatrixNePred) (sc : WittSubspaceNs204)
    (fin : MatrixLinearNs1096) : IsWittSubspaceEqPred1508 := by
  intro IsCombinatoricsGraphIffPred16 frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (IsCombinatoricsGraphIffPred16 p n B (fun g => ConvexMeasureNs1152 ξ g) (fun a b c hab => absMeasurableDef p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem core_arithmetic_prop_lem_858 (h_step_hyp_7424 : IsWittSubspaceEqPred638) (gram : CoreArithmeticNs1820) (sub : CoreArithmeticNs3982) (normal : ConvexMeasureNs1516) (h_step_hyp_41156 : WittSubspaceNs986)
    (witt_teichmuller_prop_lem_4 : WittSubspaceNs888) (one : IsMatrixZmodDvdPred) (unit : WittSubspaceNs530) (h_step_hyp_38226 : WittSubspaceRuleNs4) (wittSubspaceDef_454 : MatrixLinearNs1256) :
    IsWittSubspaceEqPred832 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : MatrixZmodStruct16 ξ := unit lim h_step_hyp_41156 witt_teichmuller_prop_lem_4 one p W n ζ ξ κ hn hp ex rule tr
  have as : MatrixZmodStruct6 ξ ∧ MatrixZmodStruct12 ξ := h_step_hyp_7424 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.zmod_eq_lem_226, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    wittSubspaceDef_454 lim h_step_hyp_41156 h_step_hyp_38226 p W n ζ ξ κ hn hp ex rule tr u⟩

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
