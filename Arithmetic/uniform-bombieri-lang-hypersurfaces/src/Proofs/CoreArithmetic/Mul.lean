import Proofs.ArtinGalois.PArtinGaloisNs3170
import Proofs.AbelianHeights.PAbelianHeightsEq
set_option autoImplicit false

theorem UniformPoints2.CoreArithmeticNs3516.P.mul (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrixLinearDef_900 : UniformBounds.IsPolynomialRingsEqPred1598) : UniformPoints2.P.IsArtinGaloisIffPred26 := by
  intro k K N _ _ _ _ _ _ _ _ galois_mem_lem_4 σ _ _ z D f
  exact UniformPoints2.CoreArithmeticNs3516.P.ideal_exists_of_prime_lem matrixLinearDef_1116 val_iff_lem_404 val_abs_ne_zero_lem_4 val_exists_lem_172 matrixLinearDef_900 f
