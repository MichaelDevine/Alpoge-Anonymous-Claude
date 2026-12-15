module

public import Proofs.WittSubspace.CoreArithmeticNs1810ConvexMeasure306
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticEq

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

section General

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def matrixDef_852 (MatrixLinearNs1918 b : ℕ) : Finset ℕ := (Finset.Icc 1 (2 * MatrixLinearNs1918 / b)).image (· * b)

def polyMatrixMatrixDef (g : Matrix (Fin 2) (Fin 2) K) (MatrixLinearNs1918 b : ℕ) (B : ℕ → MatrixLinearNs1896 M) : M.Sub (Fin (2 * MatrixLinearNs1918)) :=
  ⨆ i ∈ matrixDef_852 MatrixLinearNs1918 b, ((B i).mvpoly_poly_ideal_eq_zero_lem_10 g i).map (matrixCoeffDef_6 ((Polynomial.X : K[X]) ^ (2 * MatrixLinearNs1918 - i)) i (2 * MatrixLinearNs1918))

def matrixDef_506 (g : Matrix (Fin 2) (Fin 2) K) (MatrixLinearNs1918 b : ℕ) (B : ℕ → MatrixLinearNs1896 M) (z : M.F) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (polyMatrixMatrixDef g MatrixLinearNs1918 b B) - ConvexMeasureNs826.matrixLinearDef_900 (polyMatrixMatrixDef g MatrixLinearNs1918 b B ⊓ matrixDef_52 z MatrixLinearNs1918)

def sumDef_190 (MatrixLinearNs1918 b : ℕ) (B : ℕ → MatrixLinearNs1896 M) : ℝ :=
  ∑ i ∈ matrixDef_852 MatrixLinearNs1918 b, (B i).artinGaloisDef_56 * (2 * (i : ℝ) * b - (b : ℝ) ^ 2)

end General

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def AbsAbsVariant (b : ℕ) (B : ℕ → MatrixLinearNs1896 A.M) (v : Fin k) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918)) := polyMatrixMatrixDef (F.E.g v) F.MatrixLinearNs1918 b B

def wittSubspaceDef_330 (b : ℕ) (B : ℕ → MatrixLinearNs1896 A.M) : A.M.Sub (Fin (2 * F.MatrixLinearNs1918) × Fin k) := CoreArithmeticNs170.Sub.coreArithmeticDef_34 (F.AbsAbsVariant b B)

def delta (b : ℕ) (B : ℕ → MatrixLinearNs1896 A.M) (v : Fin k) : ℝ := matrixDef_506 (F.E.g v) F.MatrixLinearNs1918 b B (F.E.z v)

def padicValMatrixPrimeDef (ℓ : Nat.Primes) (v : Fin k) : ℝ := 2 * (2 * F.MatrixLinearNs1918 : ℕ) * padicValInt ℓ (F.matrix_linear_eq_lem_10600 v)

def matrixDef_334 (b e : ℕ) : Matrix (Fin b × Fin k) (Fin e) ℤ :=
  Matrix.of fun artinGaloisDef_1574 n => ((n : ℕ).choose (artinGaloisDef_1574.1 : ℕ) : ℤ) * F.node artinGaloisDef_1574.2 ^ ((n : ℕ) - artinGaloisDef_1574.1)

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
