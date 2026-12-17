import Proofs.MvPolynomial.MvpolyPolyFinrank14

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

theorem aux_lem_33272 : mvpolyPolyCardDef_7 := by
  intro L σ _ _ v aux_sym_6589
  have h := aux_sym_6589.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end aux_sym_5167.aux_sym_9444
