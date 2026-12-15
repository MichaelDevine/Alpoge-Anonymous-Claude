module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

def matrixDef_772 (c : ℤ) (b e : ℕ) : Matrix (Fin b) (Fin e) ℤ :=
  Matrix.of fun j n => ((n : ℕ).choose (j : ℕ) : ℤ) * c ^ ((n : ℕ) - j)

def low (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if p.2 < m then 1 else 0

def matrixDef_168 (ι : Type) [DecidableEq ι] {k : ℕ} (m : Fin k) : Matrix ι (ι × Fin k) ℤ :=
  IsCoreArithmeticExistsPred526 ℤ fun j : ι => (j, m)

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def IsPolyProdLtPred2 (b : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ b

def IsPolyProdLtPred (b i : ℕ) (m : Fin k) : ℤ[X] :=
  ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ (if w < m then i - b else i)

def polyPrimeDef_2 (i : ℕ) (v : Fin k) : ℤ[X] := ((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i

def primePrimeDef_34 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b : ℕ) (v : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b)

def IsAbsExistsPred384 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => (primePrimeDef_34 F ℓ 𝔟 b v).map (matrixCoeffDef_6 (polyPrimeDef_2 F i v) b b)

def primePrimeDef_6 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b e : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e)).map (F.matrixDef_334 b e)

def primeDef_230 (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b e : ℕ) (m : Fin k) : (A.pl ℓ).T.Sub (Fin b) :=
  (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e)).map (matrixDef_772 (F.node m) b e)

end ArtinDedekindLSeries.CoreArithmeticNs1810.WittSubspaceNs470
