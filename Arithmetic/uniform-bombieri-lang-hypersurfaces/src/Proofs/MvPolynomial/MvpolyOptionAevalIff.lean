import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly107
import Proofs.Valuation.ValuationMvpolyPoly11
import Proofs.IntermediateField.IntermediateFieldMvpolyCardEq
import Proofs.IntermediateField.IntermediateFieldFilterEnnreal
import Proofs.Weierstrass.WeierstrassDerivationPolyDefs
set_option autoImplicit false
open AuxNs AuxNs5292 AuxNs3136 aux_sym_1217.aux_sym_7037
open MvPolynomial (aeval)
open AuxNs3482.B.Z (aux_lem_8377 aux_sym_768 aux_sym_10347 aux_sym_3389 aux_sym_8407 aux_lem_2348 aux_sym_1517 aux_sym_3986 aux_sym_10828)
open AuxNs3136.WeierstrassDerivationNs (AuxStruct76)
open scoped Classical
noncomputable section

namespace AuxNs6474.AuxNs4861
attribute [local irreducible] AuxNs3482.T
section
end

section
end

section
section
end
end
theorem aux_sym_225 {g : ℕ} {a : aux_sym_4014} : AuxStruct196 g a ↔ aux_sym_1601 (Empty.elim : Empty → aux_sym_4014) g a :=
  ⟨fun h => ⟨Nat.zero_le _, aux_sym_3986 (f := fun _ : Unit => none) (fun _ _ _ => rfl) h le_rfl⟩, fun h => aux_sym_3986 (f := fun _ : Option Empty => ())
    (by rintro (_ | ⟨⟨⟩⟩) (_ | ⟨⟨⟩⟩) -; rfl) ((congrArg (aux_sym_6190 g) (funext (by rintro (_ | ⟨⟨⟩⟩); rfl))).mp h.2) le_rfl⟩

section
end

end AuxNs6474.AuxNs4861
