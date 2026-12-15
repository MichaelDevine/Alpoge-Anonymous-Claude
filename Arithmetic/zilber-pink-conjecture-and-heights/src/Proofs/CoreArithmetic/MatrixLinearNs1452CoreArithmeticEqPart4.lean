import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmetic178
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.ArtinGaloisNs1838CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : ArtinGaloisFramesNs l}
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
theorem core_arithmetic_eq_lem_24426 (coeff_nat_deg_sum_iff_lem : CoreArithmeticNs1734.IsNcardAbsExistsPred22) : ArtinGaloisNs1838.IsCoreArithmeticExistsPred30 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.core_arithmetic_le_lem_1712
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e).computable_abs_exists_lem (by omega))
  exact core_arithmetic_prop_lem_534 (core_arithmetic_eq_lem_11510 coeff_nat_deg_sum_iff_lem e) (by omega) γ δ
end PureShimura.MatrixLinearNs1452
