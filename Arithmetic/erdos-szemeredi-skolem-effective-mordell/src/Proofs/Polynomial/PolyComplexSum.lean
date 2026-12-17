import Proofs.NumberField.NumberFieldPolyFinrank11
import Proofs.Polynomial.PolyFinsetCoeff6

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380 Polynomial

theorem aux_lem_21004 : polyComplexDef_13 := by
  intro s β Q hβ h_step_45916 hQ
  exact aux_lem_21613 ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ h_step_45916 le_rfl
    fun k _ => hQ k

end aux_sym_5167.AuxNs191.AuxNs80
