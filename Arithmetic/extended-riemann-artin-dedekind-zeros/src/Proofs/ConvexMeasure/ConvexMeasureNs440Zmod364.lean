module

public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs34

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)

def zmodDef_364 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : ConvexMeasureNs1988 w (Box Q × Box N) :=
  PolynomialRingsNs52.convex_measure_prop_lem_130 1 Prod.fst (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun V : Box Q × Box N => IsZmodZmodEqPred20 V.1 V.2) convex_measure_eq_lem_6780 (IsZmodZmodEqPred6 e J u))

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs440
