module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois854
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Exp36
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LogSum12

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsArtinGaloisEqPred1026 {g : CoreArithmeticNs2422} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → WittSubspaceNs8 g, (∀ τ', a (x, τ') = (A τ').convex_measure_eq_lem_2594) ∧ (∀ τ', a (y, τ') = (B τ').convex_measure_eq_lem_2594) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ IsArtinGaloisNePred (A τ) (B τ) lo hi

def artinGaloisDef_612 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ ν : Type} [Fintype κ] {AlgebraicNumbers : ν → ℕ} (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.norm_iff_lem p).T.toConvexMeasureNs1682.X :=
  (w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W (fun α => artinGaloisDef_854 p (X (pos α))) s)

def artinGaloisDef_440 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ ν : Type} [Fintype κ] {AlgebraicNumbers : ν → ℕ} (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  coreArithmeticDef_1216 (w.A.res p.1.P) (fun α => artinGaloisDef_854 p (X (pos α))) t

open Classical in
def IsArtinGaloisPropPred70 (w : CombinatoricsGraphNs232 L) {κ ν : Type} {AlgebraicNumbers : ν → ℕ} (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → towerBound → convexMeasureDef_696 w.D ω) : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.zmodDef_188 1 (X γ) (w.artinGaloisDef_1058 1 (W h.choose)) else X γ

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
