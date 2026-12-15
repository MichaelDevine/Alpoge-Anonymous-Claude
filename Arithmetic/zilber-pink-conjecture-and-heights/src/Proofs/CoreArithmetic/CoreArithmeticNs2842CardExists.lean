import Proofs.MatrixLinear.NMatrixLinearNs1998
import Proofs.MatrixLinear.CoreArithmeticNs104CardExists80

set_option autoImplicit false
namespace MixedShimuraBounds.CoreArithmeticNs2842
theorem card_exists_lem (a : MixedShimura.CoreArithmeticStruct268) : MeasurableSubmoduleStruct4 := fun _ _ _ => OptimalSubvarieties.B.CoreArithmeticNs104.card_exists_lem_80
  ⟨a.G.f.val_fld_4024, a.G.f.val_fld_3636, a.G.f.val_fld_578, a.l.val_fld_388, a.l.val_fld_346, a.l.val_fld_1226, a.l.val_fld_5166, a.b.val_fld_3134, a.b.hB1, a.b.val_fld_5592⟩
theorem core_arithmetic_eq_lem_5166 (a : MixedShimura.CoreArithmeticStruct268) (x : MixedShimura.CoreArithmeticStruct38) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (go : OptimalSubvarieties.IsMatrixExistsPred246 9) (F : ℕ → ℕ) (f : PureShimuraBounds.PolynomialRingsNs712 F) : IsPolynomialRingsExistsPred502 F :=
  matrix_linear_eq_lem_2760 a x norm_le_lem_130 go (card_exists_lem a) F f
end MixedShimuraBounds.CoreArithmeticNs2842
