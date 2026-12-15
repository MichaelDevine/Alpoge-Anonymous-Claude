import Proofs.MatrixLinear.CoreArithmeticNs2768FinrankExistsCard
import Proofs.PolynomialRings.MatrixLinearNs176ExistsMvpolyPoly
set_option autoImplicit false
namespace UniformBounds.CoreArithmeticNs2768

theorem core_arithmetic_eq_lem_20596 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_iff_lem_404 : UniformBounds.IsMatrixLinearExistsPred654) (eta : UniformBounds.IsPolyEqPred8) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (sum_iff_lem_44 : UniformBounds.MatrixLinearStruct144) (fin : UniformBounds.IsMvpolyPolyMatrixEventuallyPred) : UniformBounds.IsArtinGaloisEqPred2246 := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine ideal_exists_of_prime_lem ?_ fin sum_iff_lem_44 ge fr f f' matrixLinearDef_1116 val_abs_ne_zero_lem_4 val_iff_lem_404 eta polynomial_rings_eq_zero_of_inj_lem_4
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => MatrixLinearNs176.ArtinGaloisStruct2 r.1 r.2 t, fun _ _ d d' => MatrixLinearNs176.val_mem_lem j t d.dual d'.dual⟩
end UniformBounds.CoreArithmeticNs2768
