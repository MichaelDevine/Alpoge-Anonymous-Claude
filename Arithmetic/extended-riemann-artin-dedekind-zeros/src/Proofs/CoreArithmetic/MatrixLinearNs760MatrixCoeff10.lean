module
public import Proofs.MatrixLinear.PlacedTensorLiouvilleHomMatrixLinearEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370SplitNatDeg16Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.MatrixLinearNs760
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026 PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

section WittSubspaceWeightsNs4

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def matrixCoeffDef_10 (F G : K[X]) (δ n : ℕ) : Matrix (Fin (δ * (n - 1) + 1)) (Fin n) K :=
  fun k i => (G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ))).coeff k

def IsNatDegLePred26 (F G : K[X]) (δ : ℕ) (a : ConvexMeasureNs1988 M) : ConvexMeasureNs1988 M := fun e =>
  ⨆ (n : ℕ) (u : K[X]) (_ : u.natDegree + (δ * (n - 1) + 1) ≤ e),
    ((a n).map (matrixCoeffDef_10 F G δ n)).map (matrixCoeffDef_6 u (δ * (n - 1) + 1) e)

theorem nat_deg_le_lem_220 (F G : K[X]) (δ : ℕ) (a : ConvexMeasureNs1988 M) : (IsNatDegLePred26 F G δ a).ConvexMeasureNs82 := by
  intro α β e
  simp only [IsNatDegLePred26, ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun hu => ?_
  have hu' : ((C α * X + C β) * u).natDegree + (δ * (n - 1) + 1) ≤ e + 1 := by
    have h1 : ((C α * X + C β) * u).natDegree ≤ (C α * X + C β).natDegree + u.natDegree :=
      natDegree_mul_le
    have h2 : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
    omega
  refine le_iSup_of_le n (le_iSup_of_le ((C α * X + C β) * u) (le_iSup_of_le hu' ?_))
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ConvexMeasureNs2026.matrix_coeff_eq_lem_4, ConvexMeasureNs2026.MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ hu]

def coreArithmeticDef_1158 (F G : K[X]) (δ : ℕ) (𝔟 : MatrixLinearNs1896 M) : MatrixLinearNs1896 M := MatrixLinearNs1896.gen _ (nat_deg_le_lem_220 F G δ 𝔟.b)

end WittSubspaceWeightsNs4

end ArtinDedekindLSeries.MatrixLinearNs760
