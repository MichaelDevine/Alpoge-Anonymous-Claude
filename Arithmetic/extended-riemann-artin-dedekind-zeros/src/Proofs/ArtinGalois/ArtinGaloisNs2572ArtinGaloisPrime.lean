module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2572

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_prime_lem_54 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η ε : ℝ} (hc : CoreArithmeticNs3040 w ω y x e δ) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) (hη : 0 ≤ η)
    (hle : δ + η ≤ ε) : CoreArithmeticNs3040 w ω y x' e ε := by
  obtain ⟨g, hg0, IsSumExistsPred28, hm⟩ := hc
  refine ⟨g, hg0, IsSumExistsPred28, ConvexMeasureNs10.ConvexMeasureNs2124.mono (ω := ω) hm (by linarith) fun P hP hd => ?_⟩
  have := dist_triangle (w.zmodZmodDef P y) (x P) (x' P)
  linarith [hx P hP]

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs2572
