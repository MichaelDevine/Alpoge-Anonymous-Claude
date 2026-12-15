import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmetic186
import Proofs.ArtinGalois.CoreArithmeticNs2466CardEq412
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
set_option autoImplicit false
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimuraBounds.ArtinGaloisNs2270

theorem core_arithmetic_prop_lem_3428 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (abs_lt_lem_418 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (fn : IsZetaLseriesExistsPred2) (cr : CoreArithmeticNs1968.IsMatrixDetCardExistsPred) (norm_sum_eq_lem_28 : CoreArithmeticNs1968.IsMvpolyPolyFinrankExistsPred30) : IsMvpolyPolyFinrankLePred4 := fun S D R a b i => by
  obtain ⟨-, -, ⟨c, l, h⟩, n⟩ := i.artin_galois_eq_lem_2130 (cr D a b)
  have B := i.abs.1
  exact ⟨2 * (R * R) + 2 + c, up (ad B (j := 3) (ad B (core_arithmetic_le_lem_90 B (IsAbelianHeightsLePred24 B (by omega)) (core_arithmetic_le_lem_90 B (j := 0) le_rfl le_rfl)) (IsAbelianHeightsLePred24 B (by omega))) (IsIdealAbsExistsPred l)),
    fun p _ v j q => CoreArithmeticNs1968.CoreArithmeticNs2466.artin_galois_prop_of_det_log_lem aut cn sl abs_lt_lem_418 fn norm_sum_eq_lem_28 h i.hasDerivDef_8 n p v j (by omega)⟩

end PureShimuraBounds.CoreArithmeticNs3352
