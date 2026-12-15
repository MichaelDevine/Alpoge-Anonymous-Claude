module
public import Proofs.CoreArithmetic.CoreArithmeticNs182CoreArithmeticLt

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

def coreArithmeticDef_740 (q MatrixLinearNs1918 k : ℕ) (A : M.Sub (Fin (2 * MatrixLinearNs1918))) : M.Sub (Fin q) :=
  A.map (matrixCoeffDef_6 ((X : K[X]) ^ k) (2 * MatrixLinearNs1918) q) ⊔ (convexMeasureDef_428 (0 : M.F) q).step ((k + 2 * MatrixLinearNs1918 : ℕ) : ℝ)

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182.CoreArithmeticNs908
