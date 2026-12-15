module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs408
public import Proofs.ArtinGalois.QuantitativeFamilyConvexMeasureNs2052
public import Proofs.CoreArithmetic.ArtinGaloisNs38IdealExists
public import Proofs.CoreArithmetic.ArtinGaloisNs38CoreArithmeticZmod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section CombinatoricsGraphNs232

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L)

def zmodZmodDef_186 {σ : Type} {q : σ → ℕ} (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) :
    σ × (L ≃ₐ[ℚ] L) → towerBound → 𝓞 L :=
  fun i o => i.2 • w.artinGaloisDef_1058 1 (X i.1) o

open Classical in
def ArtinGaloisNs3200 (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) {σ : Type} [Fintype σ]
    (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α), MatrixLinearNs1134 (fun o α => X α o) → w.ConvexMeasureNs1088 ω S n a (zmodZmodDef_186 w X) B e

def CoreArithmeticNs3040 (ω : ConvexMeasureNs10) (y : w.W.M.F) (x : ∀ P : Nat.Primes, (w.A.res P).M.F) (e δ : ℝ) : Prop :=
  ∃ g : Nat.Primes → ℝ, (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e ∧
    ω.ConvexMeasureNs2124 δ fun P => dist (w.zmodZmodDef P y) (x P) ≤ g P + δ

end CombinatoricsGraphNs232

section Data

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

def artinGaloisDef_1354 (β : Fin N × Fin n × Fin M) : ℕ → ℝ → ℝ≥0 :=
  AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f β.1 k - β.2.1) h η

def sumDef_150 (t : Fin N) : ℕ → ℝ → ℝ≥0 :=
  ∑ k' : Fin n, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f t k - k') h η

def CoreArithmeticNs1442 (r : ℕ) (β : Fin N × Fin n × Fin M) : ConvexMeasureNs188.AbsAbsStruct r :=
  coreArithmeticDef_1914 r (artinGaloisDef_1354 f h η β) (sumDef_150 (n := n) f h η β.1)

def artinGaloisDef_1022 (r : ℕ) (ℏ : ℝ) (β : Fin N × Fin n × Fin M) : ConvexMeasureNs188.AbsAbsStruct r :=
  zmodDef_240 r ℏ (artinGaloisDef_1354 f h η β) (sumDef_150 (n := n) f h η β.1)

end Data

end ArtinDedekindLSeries.ArtinGaloisNs38
