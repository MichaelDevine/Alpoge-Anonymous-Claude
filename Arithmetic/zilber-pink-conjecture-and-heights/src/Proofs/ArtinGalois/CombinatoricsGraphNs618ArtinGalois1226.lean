module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisStruct158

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

def artinGaloisDef_1226 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.PolynomialRingsNs1196 sc (q α) (a α)) (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α))
    {Θ : κ → Type} (V : ∀ α, towerBound → Θ α) (MatrixLinearNs1282 : w.W.M.F) (s : κ → CoreArithmeticNs226 L → ℝ) (p : CoreArithmeticNs226 L) : ℝ :=
  (w.norm_iff_lem p).b ((w.artinGaloisDef_958 J X ⊞₂ MatrixLinearNs1282) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W (fun o α => V α o))
    ((w.norm_iff_lem p).nu_2 (coreArithmeticDef_1216 w.W (fun α o => (p.1.ι (w.artinGaloisDef_1058 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def artinGaloisDef_124 (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → CoreArithmeticNs226 L → ℝ) (p : CoreArithmeticNs226 L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def artinGaloisDef_800 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, towerBound → convexMeasureDef_696 w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  coreArithmeticDef_1216 w.W (fun α o => p.1.ι (w.artinGaloisDef_1058 1 (Y α) o)) t

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
