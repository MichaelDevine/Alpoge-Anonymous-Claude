module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634
public import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart8
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure428Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

def convexMeasureDef_306 (c : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -c; 0, 1]

structure WittSubspaceNs1028 (A : MatrixLinearNs110) (k : ℕ) where
  E : WittSubspaceNs624 A k
  node : Fin k → ℤ
  inj : Function.Injective node
  prop_fld_1092 : ∀ v, E.submoduleZmodDef_2 v = convexMeasureDef_306 (node v)
  MatrixLinearNs1918 : ℕ
  prop_fld_2390 : 1 ≤ MatrixLinearNs1918
  witt_subspace_eq_lem_1032 : ∀ v, E.R v = MatrixLinearNs1918
  two_le : 2 ≤ k

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def IsConvexMeasureExistsPred2 (a : ℕ) (w : Fin k) : ℤ × ℤ := ((a : ℤ) * F.node w + 1, a)

def u (a : ℕ) (w v : Fin k) : ℤ := (a : ℤ) * (F.node w - F.node v) + 1

def polyProdDef_6 (v : Fin k) : ℤ[X] := ∏ w ∈ Finset.univ.erase v, (Polynomial.X - Polynomial.C (F.node w))

def polyProdDef_4 : ℤ[X] := ∏ w, (Polynomial.X - Polynomial.C (F.node w))

def matrix_linear_eq_lem_10600 (v : Fin k) : ℤ := (F.polyProdDef_6 v).eval (F.node v)

def MatrixLinearNs596 (v : Fin k) : ℝ := Real.log |(F.matrix_linear_eq_lem_10600 v : ℝ)|

def padicValLogPrimeDef_2 (v : Fin k) (ℓ : Nat.Primes) : ℝ := padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) * Real.log ℓ

def S : A.M.Sub (Fin (2 * F.MatrixLinearNs1918) × Fin k) := CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => matrixDef_52 (F.E.z v) F.MatrixLinearNs1918

def MatrixLinearNs16 : Matrix (Fin (k * (2 * F.MatrixLinearNs1918))) (Fin (2 * F.MatrixLinearNs1918) × Fin k) ℤ :=
  Matrix.of fun n artinGaloisDef_1574 => ((Polynomial.X - Polynomial.C (F.node artinGaloisDef_1574.2)) ^ (artinGaloisDef_1574.1 : ℕ) * F.polyProdDef_6 artinGaloisDef_1574.2 ^ (2 * F.MatrixLinearNs1918)).coeff n

def CoreArithmeticNs3758 : ℝ :=
  (1 - 1 / (k : ℝ)) * ∑ v, tensorLiouvilleDef_126 (F.E.z v) (F.E.matrixLinearDef_38.convex_measure_eq_lem_120 ((F.node v : ℚ), 1)) -
    (1 - 1 / (2 * k : ℝ)) * F.E.matrixLinearDef_38.convexMeasureDef_492 F.E.matrixLinearDef_38 + 1 / 2 * ∑ v, norm_integral_eq_of_measurable_lem (F.E.z v) ^ 2

def IsSchemesCurvesNeZeroPred10 (v : Fin k) : A.M.F := (F.E.z v).convex_measure_eq_lem_126 F.MatrixLinearNs1918

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
