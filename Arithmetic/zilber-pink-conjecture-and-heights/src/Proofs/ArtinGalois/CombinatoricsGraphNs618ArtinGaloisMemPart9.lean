module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def IsArtinGaloisMemPred70 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) (α : κ) : ℕ :=
  if α ∈ S then N' α else N α

instance IsArtinGaloisMemPred70.val_fld_3506 {κ : Type} [DecidableEq κ] (S : Finset κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
    [∀ α, NeZero (N' α)] (α : κ) : NeZero (IsArtinGaloisMemPred70 S N N' α) :=
  ⟨by unfold IsArtinGaloisMemPred70; split_ifs <;> exact NeZero.ne _⟩

def IsArtinGaloisPropPred112 (w : CombinatoricsGraphNs232 L) {κ : Type} [DecidableEq κ] (S : Finset κ) {N N' : κ → ℕ}
    (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α)) (Y' : ∀ α, towerBound → convexMeasureDef_696 w.D (N' α)) :
    ∀ α, towerBound → convexMeasureDef_696 w.D (IsArtinGaloisMemPred70 S N N' α) :=
  fun α => if h : α ∈ S then cast (by simp [IsArtinGaloisMemPred70, h]) (Y' α) else cast (by simp [IsArtinGaloisMemPred70, h]) (Y α)

def artinGaloisDef_1612 (w : CombinatoricsGraphNs232 L) {κ ν : Type} {AlgebraicNumbers : ν → ℕ} (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → towerBound → convexMeasureDef_696 w.D ω) (α : κ) : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers (pos α)) :=
  w.zmodDef_188 1 (X (pos α)) fun o => -w.artinGaloisDef_1058 1 (W α) o

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs2280
