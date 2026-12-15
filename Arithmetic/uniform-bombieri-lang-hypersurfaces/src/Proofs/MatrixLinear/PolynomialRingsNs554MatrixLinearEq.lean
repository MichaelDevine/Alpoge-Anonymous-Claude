import Proofs.PolynomialRings.UniformBoundsCoreArithmeticNs812
import Proofs.MatrixLinear.MatrixLinearNs1734ProdEq2

set_option autoImplicit false
namespace UniformBounds.PolynomialRingsNs554
open DynamicalSetting (ArtinGaloisStruct462)

theorem matrix_linear_eq_lem_1048 : UniformBounds.IsSubmoduleSubsetPred := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g M x Ψ a X l e h δ lam W ρ w c c₀ matrixLinearDef_184 sub top ch ConvexMeasureNs1902 CoreArithmeticNs2152 matrixDef_896 hρ γ hγ v core_arithmetic_eq_lem_15176
  letI : Algebra ArtinGaloisStruct462 K := ((algebraMap F K).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply ArtinGaloisStruct462 F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  obtain rfl := ch.mon.1
  exact MatrixLinearNs1734.matrix_linear_prop_of_mvpoly_poly_lem_342 tb f g (fun _ m => Submodule.subset_span m) matrixLinearDef_184.one.1 matrixLinearDef_184.mul matrixLinearDef_184.wr matrixLinearDef_184.ext sub top ch.ne.1 ch.ne.2 ch.mem.1 ch.mem.2 ch.mon.2 ConvexMeasureNs1902 CoreArithmeticNs2152 matrixDef_896.2 hρ γ hγ v core_arithmetic_eq_lem_15176

end UniformBounds.PolynomialRingsNs554
