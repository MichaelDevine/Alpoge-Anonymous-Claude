import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRingsNs1378

open MvPolynomial Finsupp
noncomputable section
namespace Arithmetic2.PolynomialRingsNs1992

theorem polynomial_rings_eq_lem_7398 : MvpolyPolyCardStruct72 := by
  intro L σ _ _ v core_arithmetic_eq_lem_15176
  have h := core_arithmetic_eq_lem_15176.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end Arithmetic2.PolynomialRingsNs1992
