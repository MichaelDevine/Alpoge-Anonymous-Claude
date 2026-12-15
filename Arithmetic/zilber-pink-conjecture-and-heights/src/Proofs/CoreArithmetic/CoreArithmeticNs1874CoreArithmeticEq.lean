import Proofs.CoreArithmetic.CoreArithmeticNs1874CoreArithmeticNs1036
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ Λ' : ArtinGaloisFramesNs l} {ν μ ρ q q' : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' : CoreArithmeticNs1920 n R} {ϖ : Rˣ}
variable {R' : Type} [CommRing R'] (φ : R →+* R')
end
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {g g' b : CoreArithmeticNs1920 n K} (φ : CombinatoricsGraphNs1016 O ϖ)
include φ
variable (γ' : CoreArithmeticNs1036 H O.toSubring)
include γ'
omit φ γ'
theorem core_arithmetic_eq_lem_12020 : CoreArithmeticNs1734.IsCoreArithmeticMemPred26 := fun _ _ _ σ => σ.core_arithmetic_le_lem_1712.core_arithmetic_eq_lem_240 fun c h => ⟨h.1, fun _ K _ _ _ ι ok _ =>
  sum_eq_zero_lem_152 ⟨(h.2 c le_rfl K ok.unit').1, (h.2 c le_rfl K ok.unit').2⟩ ι⟩
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
