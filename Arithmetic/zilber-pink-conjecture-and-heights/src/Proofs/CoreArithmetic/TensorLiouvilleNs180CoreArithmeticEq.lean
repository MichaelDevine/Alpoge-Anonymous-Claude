import Proofs.MatrixLinear.TensorLiouvilleNs180ComplexAnalytic2
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.TensorLiouvilleNs180MatrixDetExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Finset PolynomialRingsNs280 PureShimura.L Complex
open CoreArithmeticNs3762 (Frame ComplexAnalyticNs64 Over ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open CoreArithmeticNs1734 (ConvexMeasureNs1330 MatrixLinearNs1196 SchemesCurvesNs588 CoreArithmeticNs2796 coreArithmeticDef_382 TensorLiouvilleNs16 CoreArithmeticNs3732 IsArtinGaloisNeZeroPred6 IsSumEqPred30)
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ}
section
variable {s : CoreArithmeticNs3762.WittSubspaceNs8} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
variable (F : Frame s y E)
include F
variable (hy : y ∈ D.X)
include hy
end
variable {C : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime] (e : ConvexMeasureNs1330 D C p) {R : Type} [CommRing R]
theorem core_arithmetic_eq_lem_11332 (mvpoly_poly_tot_deg_exists_lem_44 : CoreArithmeticNs1734.IsCoprimeEqPred) (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) : IsMatrixDetExistsPred40 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => matrix_linear_eq_of_det_lem_16 e mvpoly_poly_tot_deg_exists_lem_44 coeff_nat_deg_sum_iff_lem a⟩
end PureShimura.TensorLiouvilleNs180
