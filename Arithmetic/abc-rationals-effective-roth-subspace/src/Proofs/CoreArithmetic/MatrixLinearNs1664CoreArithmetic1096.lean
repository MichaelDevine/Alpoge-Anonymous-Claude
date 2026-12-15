import Proofs.WittSubspace.ExplicitBoundsLogLe1324
import Proofs.CoreArithmetic.ExplicitBoundsLogAbsLe
import Proofs.PolynomialRings.ExplicitBoundsExpAbsLe
import Proofs.WittSubspace.ExplicitBoundsProd14
import Proofs.WittSubspace.ExplicitBoundsPadicPrimeAbs
import Proofs.WittSubspace.WittSubspaceNs940AbsPred40
import Proofs.WittSubspace.Arithmetic2ArtinGaloisPart2
import Proofs.MatrixLinear.MatrixLinearNs1650SubmodulePrimeAbs
import Proofs.ConvexMeasure.ConvexMeasureNs1770Abs456
import Proofs.WittSubspace.WittSubspaceNs1048MvpolyPoly646

section

namespace ExplicitBounds.MatrixLinearNs1664


theorem coreArithmeticDef_1096 : WittSubspaceNs940.MvpolyPolyCardStruct80 :=
    fun _ _ F z _ _ _ hF hA hB hc hz => log_supp_le_of_mvpoly_poly_lem_4 F z hF hA hB hc hz

theorem core_arithmetic_ne_zero_lem_704 : WittSubspaceNs940.IsWittSubspaceExistsPred194 := fun _ E _ hd hX => core_arithmetic_le_lem_1808 E hd hX

theorem witt_subspace_lt_lem_72 : WittSubspaceNs940.FinrankLogSumStruct :=
    fun _ _ t _ hB hB₀ => card_exists_of_log_height_lem t hB hB₀

theorem core_arithmetic_eq_lem_304 : WittSubspaceNs940.PrimeStruct86 :=
    fun _ _ cls _ _ _ hb matrix_det_le_of_cont_lem hd => witt_subspace_le_of_prime_lem_12 cls hb matrix_det_le_of_cont_lem hd

theorem padic_val_log_prime_eq_lem : WittSubspaceNs940.PadicValLogPrimeStruct6 :=
    fun _ _ cls _ _ hx hy => padic_val_log_eq_of_sum_lem cls hx hy

end ExplicitBounds.MatrixLinearNs1664
