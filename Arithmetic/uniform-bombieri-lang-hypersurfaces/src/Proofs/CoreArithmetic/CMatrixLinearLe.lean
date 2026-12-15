import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.PolynomialRings.CMatrixLinearEq

set_option autoImplicit false
namespace UniformPoints2.CoreArithmeticNs1960.C
open DynamicalSetting (ArtinGaloisStruct462)

theorem matrix_linear_le_lem_224 : UniformPoints2.C.IsSubmoduleExistsPred114 := by
  intro F K S β σ κ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s ξ y D Δ tb f g N x Ψ ι τ Θ a b u m w lam W ac h_ne_zero_hyp_1596 ⟨o, top, q, X, ch, polynomial_rings_iff_lem_290⟩ hb matrixDef_896
  letI : Algebra ArtinGaloisStruct462 K := ((algebraMap F K).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 K S := IsScalarTower.of_algebraMap_eq fun t =>
    (IsScalarTower.algebraMap_apply ArtinGaloisStruct462 F S t).trans (IsScalarTower.algebraMap_apply F K S _)
  exact ideal_exists_of_prime_lem ac.one.1 ac.mul tb f g ac.ext ac.one.2.1 ac.one.2.2 h_ne_zero_hyp_1596 o top (fun _ => rfl) ch polynomial_rings_iff_lem_290 hb matrixDef_896.2

end UniformPoints2.CoreArithmeticNs1960.C
