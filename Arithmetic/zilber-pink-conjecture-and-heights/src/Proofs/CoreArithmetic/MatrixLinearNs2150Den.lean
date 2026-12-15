import Proofs.PolynomialRings.MixedShimuraSchemesCurves666
import Proofs.MatrixLinear.MatrixLinearNs2150SuppSum
import Proofs.MatrixLinear.MatrixLinearNs2150DetNeZero
import Proofs.CoreArithmetic.MixedShimuraCoreArithmeticStruct268

set_option autoImplicit false
namespace MixedShimura.MatrixLinearNs2150
theorem den (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) : MvpolyPolyStruct118 := fun _ _ _ h₀ _ _ _ _ e =>
  polynomial_rings_prop_of_submodule_sum_lem e a.l.val_fld_388 a.l.val_fld_346 a.l.val_fld_1226 a.l.val_fld_5166 a.G.f.val_fld_574 a.G.f.val_fld_4024 x.hc x.matrix_linear_prop_lem_1014 artinGaloisDef_260 h₀
theorem polynomial_rings_eq_lem_3638 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) : ArtinGaloisStruct624 := fun _ _ _ h₀ _ _ _ _ e _ h =>
  ⟨fun _ _ => det_ne_zero_lem_44 artinGaloisDef_260 h₀, mvpoly_poly_matrix_mem_lem_10 e artinGaloisDef_260 h₀ a.l.val_fld_5166 x.hc x.matrix_linear_prop_lem_1014 h⟩
theorem matrix_linear_mem_lem_2748 (a : CoreArithmeticStruct268) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) : IsNormAbsSumExistsPred2 := fun _ _ _ h₀ _ _ _ _ e => norm_abs_sum_exists_lem e a.l.val_fld_388 a.l.val_fld_5166 a.G.f.val_fld_574 artinGaloisDef_260 h₀
end MixedShimura.MatrixLinearNs2150
