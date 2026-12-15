module
public import Proofs.ArtinGalois.FieldArtinGalois416
public import Proofs.ArtinGalois.FieldMatrixDetEq

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048

open PlacedTensorLiouville AnalyticZeroFree AnalyticZeroFree.Field CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) {k : ℕ}

def artin_galois_le_lem_2990 (k b : ℕ) : ℕ := 2 * k * b

def coeffAbsSumDef {h : ConvexMeasureReductionNs L} (E : h.ArtinGaloisNs1830 k) (v : Fin k) : (𝓞 L)[X] := ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v) 0

def artinGaloisDef_1036 {h : ConvexMeasureReductionNs L} (E : h.ArtinGaloisNs1830 k) (v : Fin k) : (𝓞 L)[X] := ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 v) 1

def primeZmodPrimeDef {h : ConvexMeasureReductionNs L} (E : h.ArtinGaloisNs1830 k) : (𝓞 L)[X] := ∏ v, coeffAbsSumDef E v

def coeffSumDef_4 (F : (𝓞 L)[X]) (d : ℕ) (p : L × L) : L :=
  ∑ i ∈ Finset.range (d + 1), ((F.coeff i : 𝓞 L) : L) * p.1 ^ i * p.2 ^ (d - i)

def artinGaloisDef_408 {h : ConvexMeasureReductionNs L} (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (v : Fin k) (a : ℤ) (e : ℕ) : h.W.M.Sub (Fin e) :=
  CoreArithmeticNs170.Sub.map (ConvexMeasureNs2026.matrixDef_736 (E.g v) e) (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin e => (z v).step ((a : ℝ) - (i : ℝ)))

def primeDef_2 (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin k × Fin (2 * b)) :=
  ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun p : Fin k × Fin (2 * b) => (z p.1).step ((b : ℝ) - (p.2 : ℝ))

def ArtinGaloisStruct2 {h : ConvexMeasureReductionNs L} (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Matrix (Fin k × Fin (2 * b)) (Fin (artin_galois_le_lem_2990 k b)) (𝓞 L) :=
  fun p j => (ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 p.1)⁻¹ 0 ^ (j : ℕ) * ConvexMeasureNs2026.matrixMatrixDef_274 (E.submoduleZmodDef_2 p.1)⁻¹ 1 ^ (artin_galois_le_lem_2990 k b - 1 - j)).coeff p.2

def polynomialRingsDef_2 {h : ConvexMeasureReductionNs L} (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin k × Fin (2 * b)) (𝓞 L) :=
  fun r p => (coeffAbsSumDef E p.1 ^ (p.2 : ℕ) * artinGaloisDef_1036 E p.1 ^ (2 * b - 1 - p.2) *
    ∏ v' ∈ Finset.univ.erase p.1, coeffAbsSumDef E v' ^ (2 * b)).coeff r

def matrix_det_ne_zero_of_lin_indep_lem_4 {h : ConvexMeasureReductionNs L} (E : h.ArtinGaloisNs1830 k) (b : ℕ) : Matrix (Fin (artin_galois_le_lem_2990 k b)) (Fin (artin_galois_le_lem_2990 k b)) (𝓞 L) :=
  fun r m => (primeZmodPrimeDef E ^ ((artin_galois_le_lem_2990 k b - 1 - m) / k) * X ^ (m : ℕ)).coeff r

def artinGaloisDef_1432 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (artin_galois_le_lem_2990 k b)) :=
  CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF (ArtinGaloisStruct2 E b)) (primeDef_2 h z b)

def polynomialRingsDef_682 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (b : ℕ) : h.W.M.Sub (Fin (artin_galois_le_lem_2990 k b)) :=
  CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (toF (matrix_det_ne_zero_of_lin_indep_lem_4 E b)) (artinGaloisDef_1432 h E z b)

def matrixDef_2 (E : h.ArtinGaloisNs1830 k) (z : Fin k → h.W.M.F) (b : ℕ) : ℝ :=
  h.sumDef_304 (polynomialRingsDef_682 h E z b) - h.sumDef_304 (primeDef_2 h z b)

def artinGaloisDef_522 (z : Fin k → h.W.M.F) (b : ℕ) : Fin k → h.W.M.F := fun v => (z v).convex_measure_le_lem_8 (b : ℝ≥0)

end ArtinDedekindLSeries.ArtinGaloisNs38.MatrixLinearNs2048
