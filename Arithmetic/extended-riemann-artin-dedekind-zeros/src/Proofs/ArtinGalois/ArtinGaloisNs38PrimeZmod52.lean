module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ArtinGalois.ArtinDedekindLSeriesFieldArtinGalois898

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def primeZmodDef_52 (w : CombinatoricsGraphNs232 L) (P : Nat.Primes) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ}
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n)) : (w.A.res P).M.F :=
  w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) => A ν.1.1 ν.1.2)
    fun (ν : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) o => ConvexMeasureNs188.sumDef_528 (s ν.2) (fun i => E ((ν.1.1, i), ν.2) o) ν.1.2

open Classical in
def MatrixLinearExpansionNs (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (S : ℝ) (n : ℕ) {κ : Type} [Fintype κ] {r : ℕ} (q : ℕ) [NeZero q]
    (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (s : ∀ P : Nat.Primes, (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
    (R B e δ : ℝ) : Prop :=
  ∀ Z : κ × Fin (r + 1) → towerBound → convexMeasureDef_696 w.D q, MatrixLinearNs1134 (fun o (ν : κ × Fin (r + 1)) => Z ν o) →
    ∃ y : w.W.M.F, w.IsRat y R B ∧
      ∀ E : (P : Nat.Primes) → (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
        (∀ P ∈ ω.S, w.IsPrimeZmodPropPred2 P n (tau_2 S) (E P) fun ν => w.artinGaloisDef_1058 1 (Z ν)) →
          CoreArithmeticNs3040 w ω y (fun P => primeZmodDef_52 w P n A (s P) (E P)) e δ

def ContainsSpecialLinear (ω : ConvexMeasureNs10) (S : ℝ) (n q : ℕ) : Prop := ∀ P ∈ ω.S, ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q

def ConvexMeasureNs1968 (ω : ConvexMeasureNs10) (n k : ℕ) {N : ℕ} (f : Fin N → ℤ → ℕ) (β₀ h η : ℝ) : Prop :=
  0 < h ∧ 0 < η ∧ 1 ≤ n ∧ k ≤ n ∧ (∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) ∧ β₀ ≤ 1 / 100 ∧ 1 ≤ h ∧
    ∀ P ∈ ω.S, 2 * h ≤ ((P : ℕ) : ℝ)

end ArtinDedekindLSeries.ArtinGaloisNs38
