module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs1896
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {k : ℕ}

def artinGaloisDef_416 (E : h.ArtinGaloisNs1830 k) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) e) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin e => (E.z v).step ((a : ℝ) - (i : ℝ)))

def polyDef_126 (E : h.ArtinGaloisNs1830 k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  ⨅ v, artinGaloisDef_416 E v (n * s v) e

open Polynomial in
def coreArithmeticDef_298 (h : ConvexMeasureReductionNs L) (q : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub (Fin (r - q)) :=
  CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF (ConvexMeasureNs2026.matrixCoeffDef_6 (X ^ q : (𝓞 L)[X]) (r - q) r)) G

def convexMeasureDef_810 (h : ConvexMeasureReductionNs L) (i : ℕ) {r : ℕ} (G : h.W.M.Sub (Fin r)) : h.W.M.Sub Unit :=
  CoreArithmeticNs170.Sub.map (toF (ConvexMeasureNs2026.artinGaloisDef_50 (𝓞 L) (r - i) 0)) (coreArithmeticDef_298 h i G)

theorem matrix_eq_lem_1866 (e : ℕ) :
    (toF (ConvexMeasureNs2026.artinGaloisDef_50 (𝓞 L) e 0) : Matrix Unit (Fin e) L) = ConvexMeasureNs2026.matrixDef_770 ((0 : L), (1 : L)) e := by
  ext u j
  by_cases hj : (j : ℕ) = 0
  · simp [toF, ConvexMeasureNs2026.artinGaloisDef_50, ConvexMeasureNs2026.matrixDef_770, hj]
  · simp [toF, ConvexMeasureNs2026.artinGaloisDef_50, ConvexMeasureNs2026.matrixDef_770, hj, zero_pow hj]

end ArtinGaloisNs1896
end AnalyticZeroFree.Field
