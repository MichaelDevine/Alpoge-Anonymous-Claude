module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

structure Data2 (M : ConvexMeasureNs826.{0} K) (k : ℕ) where
  g : Fin k → Matrix (Fin 2) (Fin 2) K
  det : ∀ v, (g v).det ≠ 0
  IsMatrixLePred24 : Pairwise fun v w => g v 0 0 * g w 0 1 ≠ g v 0 1 * g w 0 0
  z : Fin k → M.F
  R : Fin k → ℕ
  int : ∀ v, ConvexMeasureNs836 (z v) (R v)

namespace Data2
variable {k : ℕ} (D : Data2 M k)
def PolynomialRingsNs1248 : ℕ := ∑ v, D.R v
def matrix_linear_prop_of_mvpoly_poly_lem_16 (v : Fin k) (p : K × K) : K := D.g v 0 0 * p.1 + D.g v 0 1 * p.2
def MatrixLinearNs2764 (p : K × K) : Prop := p ≠ 0 ∧ ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v p ≠ 0
def polynomialRingsDef_1168 (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (sum_eq_of_has_deriv_lem fun j : Fin e => (D.z v).step (D.R v - j)).map (matrixDef_736 (D.g v) e)
def matrix_linear_le_lem_1634 (e e' : ℕ) : M.Sub (Fin e') := ⨆ i : Fin (e' - e + 1), (D.polynomialRingsDef_1168 e).map (matrixCoeffDef_6 (X ^ (i : ℕ)) e e')
def matrix_linear_le_lem_1336 : K[X] := ∏ v, matrixMatrixDef_274 (D.g v) 0 ^ (2 * D.R v)
def matrix_linear_le_lem_2438 (e : ℕ) : ConvexMeasureNs1988 M := fun e' =>
  (D.matrix_linear_le_lem_1634 (min e (2 * D.PolynomialRingsNs1248 + 1)) (e' + 2 * D.PolynomialRingsNs1248)).tensorLiouvilleDef_10 (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e' (e' + 2 * D.PolynomialRingsNs1248))
def rho (e : ℕ) : ℝ := ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 (e - 1))
def IsArtinGaloisLtPred2 (a : ℝ) : ℕ := ((D.PolynomialRingsNs1248 : ℤ) - ⌈a⌉ + 1).toNat

def IsInjSumEqPred2 (𝔟 : MatrixLinearNs1896 M) : ℝ := ∑ v, 𝔟.matrixDef_630 (D.g v) (D.z v) (D.R v) - 𝔟.matrix_linear_le_lem_12
def PolynomialRingsLemmasNs (c : CoreArithmeticNs2430 M) : ℝ := ∑ v, c.matrixDef_630 (D.g v) (D.z v) (D.R v) - c.matrix_linear_le_lem_12
end Data2
end ConvexMeasureNs2026
end PlacedTensorLiouville
