import Proofs.General.SumLe
import Proofs.NumberField.NumberFieldLog5
import Proofs.WittVector.WittMvpolyMatrixEq6
import Proofs.NumberField.NumberFieldPlaceMatrixEq5
import Proofs.NumberField.NumberFieldMvpolyPrime5
import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2
import Proofs.MvPolynomial.MvpolyRingHomAlgHomLe5
import Proofs.MvPolynomial.MvpolyPolyIdealInjective
import Proofs.Polynomial.PolyNormNnreal
import Proofs.Polynomial.PolyRingHomAlgHomEq3
import Proofs.MvPolynomial.MvpolyComplexNormEq
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe3
import Proofs.MvPolynomial.MvpolyPolyLe
import Proofs.General.AuxLemmas440

namespace aux_sym_5167.One
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037

theorem aux_lem_8026 (model : auxDef_1115) : AuxStruct37 :=
  ⟨aux_sym_2194, aux_lem_33053, aux_lem_30212, aux_lem_21297, model, aux_lem_23472⟩

open aux_sym_5167.aux_sym_10678.AuxNs6472 in
theorem aux_lem_18971 : AuxNs3049 AuxNs279.auxDef_12750 := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  AuxNs279.aux_nonempty_lem_87 aux_lem_28497 aux_lem_7820 aux_lem_19055 aux_lem_3140 aux_sym_4325
    (aux_lem_22430 aux_lem_7820 (aux_lem_21471 aux_lem_19055)) (fun _ => le_rfl) S hd hX hdb hrel

theorem aux_lem_13272 (step : AuxNs57) : aux_sym_4157.SharpInequalityAllDegreesInternal := fun d n F _ _ hF x h0 h1 =>
  (aux_lem_4351 aux_lem_18971 aux_sym_10678.AuxNs6472.log_lt_of_number_field_finrank_lem aux_sym_10678.AuxNs6472.aux_lem_31361
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (aux_lem_25482 d n)))

theorem aux_iff_lem_1743 : aux_sym_4157.SharpInequalityAllDegreesInternal ↔ aux_sym_4157.auxDef_1039 := Iff.rfl

end aux_sym_5167.One
