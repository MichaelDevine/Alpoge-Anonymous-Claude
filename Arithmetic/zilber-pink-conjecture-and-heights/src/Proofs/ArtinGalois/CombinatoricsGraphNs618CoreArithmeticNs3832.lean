module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def CoreArithmeticNs3832 (h : ConvexMeasureReductionNs L) (u : h.W.M.F) : Prop := ∃ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 ∧ h.W.F x = u

def IsArtinGaloisEqPred1330 (h : ConvexMeasureReductionNs L) : Prop :=
  ∀ (p : CoreArithmeticNs226 L) (x x' : ConvexMeasureNs406 CombinatoricsGraphNs16), x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 →
    dist ((h.norm_iff_lem p).nu_2 (h.W.F x)) ((h.norm_iff_lem p).nu_2 (h.W.F x')) = dist (h.W.F x).matrix_linear_eq_lem_3254 (h.W.F x').matrix_linear_eq_lem_3254

theorem artin_galois_eq_lem_4758 (h : ConvexMeasureReductionNs L) : IsArtinGaloisEqPred1330 h := fun p _ _ hx hx' =>
  h.convex_measure_eq_lem_1334 p hx hx'

end AnalyticZeroFree.Field.Quantitative
