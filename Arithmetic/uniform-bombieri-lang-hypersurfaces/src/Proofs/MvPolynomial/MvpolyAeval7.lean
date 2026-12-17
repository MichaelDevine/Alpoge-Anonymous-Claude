import Proofs.NumberField.NumberFieldMvpolyFinrank103
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs1180

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 AuxNs228

def AuxNs112 : Prop := ∃ (g : ℕ) (Y : AuxNs2966 1), Y.n = 1 ∧ AuxStruct29 (M := 1) g ![X 0 * X 1 * (X 1 - X 0)] (fun _ => 3) ![] ∧
  Y.AuxNs32 g ∧ aeval Y.x (X 0 * X 1 * (X 1 - X 0) : MvPolynomial (Fin 2) ℤ) ≠ 0 ∧
  mvpolyAlgHomDef_23 Y ![X 0 * X 1 * (X 1 - X 0)] 3 ∧ ∀ (F : Type) [Field F] (t : F), AuxNs3351 Y.x ![1, t]

def auxDef_14124 : Prop := AuxNs5782.auxDef_13547 → AuxNs112

end aux_sym_5167.AuxNs1180
