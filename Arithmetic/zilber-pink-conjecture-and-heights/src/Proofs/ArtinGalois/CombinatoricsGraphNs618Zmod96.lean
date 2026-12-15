module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def zmodDef_96 {h : ConvexMeasureReductionNs L} (ν : h.ConvexMeasureNs) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.galoisLogCardDef p * (h.norm_iff_lem p).b y (ν.n p)

end AnalyticZeroFree.Field.Quantitative
