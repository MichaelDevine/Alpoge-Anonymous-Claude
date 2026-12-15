module

public import Proofs.ConvexMeasure.CoreArithmeticNs32EntryLift
public import Proofs.ConvexMeasure.FullLinearRecurrenceExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

def IsZmodEqPred18 (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : AbsAbsStruct r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def IsZmodPropPred {sc : CoreArithmeticNs3364} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α)) :
    ConvexMeasureNs1988 w (∀ α, ZMod (Q α)) :=
  ConvexMeasureNs1988.coreArithmeticDef_34 fun α => ConvexMeasureNs1988.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toArtinGaloisNs814.toConvexMeasureNs1988

def primeZmodDef_22 (P : Nat.Primes) (n : ℕ) (a : Φ → AbsAbsStruct r) (E : towerBound → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : Node2) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then core_arithmetic_prop_lem_1546 Finset.univ fun φ => IsAbsZmodPropPred8 (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

def primeZmodDef_56 (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : towerBound → ∀ α : Φ × Fin (r + 1), ZMod (Q α)) :
    (w.core P).W'.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range r) (fun i => IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' fun o => IsZmodZmodLePred6 i (A o)) ⊞₂
    ρ₀ • IsMvpolyPolyIdealEqZeroPred12 (w.core P).W' A

end ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1846
