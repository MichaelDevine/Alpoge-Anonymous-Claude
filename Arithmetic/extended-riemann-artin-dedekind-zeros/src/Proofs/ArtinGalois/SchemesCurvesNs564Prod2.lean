module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : SchemesCurvesNs564 L)

def prodDef_2 (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) : E.w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range r) fun j => (σ j - σ (j + 1)).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 (j + 1) X)

def IsArtinGaloisLePred72 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 ≤ q ∧ E.P ^ r * E.Υ ^ 4 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

open Classical in
def artinGaloisDef_1080 (τ : L ≃ₐ[ℚ] L) (i f : ℕ) : ArtinGaloisNs950 L := fun τ' j => if τ' = τ ∧ j = i then f else 0

open Classical in
def IsArtinGaloisLtPred86 (σ : ℕ → ℝ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : ConvexMeasureNs1294 L :=
  fun τ j k => if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0

open Classical in
def IsArtinGaloisLtPred38 (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) : ConvexMeasureNs1294 L :=
  fun τ j k => if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0

end ArtinDedekindLSeries.SchemesCurvesNs564

end
