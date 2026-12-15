import Proofs.CoreArithmetic.CoreArithmeticNs1968InjEq154
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1968CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2402IdealPrimeAbs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PowerSeries
namespace CoreArithmeticNs3006
variable {n l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l} {A : Type} [CommRing A] {Z : IsPolynomialRingsEqPred490 n A}
end CoreArithmeticNs3006
theorem core_arithmetic_eq_lem_5464 (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsIdealPrimeExistsPred20 := fun s => by
  obtain ⟨c, c0, g⟩ := ideal_prime_abs_le_lem s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨core_arithmetic_ne_zero_lem_70, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact CoreArithmeticNs3006.ideal_exists_of_prime_lem_2 e.toPolynomialRingsNs1658 e.v.hp.1 core_arithmetic_ne_zero_lem_70 (coeff_nat_deg_sum_iff_lem.2 p e).2.2.1 g
end PureShimura.CoreArithmeticNs1968
