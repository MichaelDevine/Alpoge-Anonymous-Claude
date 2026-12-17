import Proofs.Valuation.ValuationMvpolyPolyLe2
import Proofs.MvPolynomial.MvpolyPolyAlgHomLe3

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_4329 : mvpolyPolyCoeffDef_24 := by
  intro k K _ _ _ n j ξ w hξ
  constructor
  · exact AuxNs1084.mvpoly_poly_eq_zero_lem_14 ξ w hξ
  · rintro ⟨Q, hQ, -, hw, hb⟩
    exact AuxNs1084.of_mvpoly_poly_lem_54 ξ w Q hQ hw hb

end aux_sym_5167.AuxNs5459
