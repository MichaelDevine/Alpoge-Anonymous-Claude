import Proofs.General.AuxLemmas1213
import Proofs.MvPolynomial.MvpolyPolyMatrix128
import Proofs.IntermediateField.IntermediateFieldValuationDerivation60
import Proofs.NumberField.NumberFieldNormLogLe3
import Proofs.General.AuxLemmas1212
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationLt
import Proofs.NumberField.NumberFieldDerivationMvpolyEqZero
import Proofs.Derivation.DerivationMvpolySubmodule7

namespace aux_sym_5167.AuxNs1827
open aux_sym_5167.V aux_sym_5167.aux_sym_6159 aux_sym_5167.AuxNs5494

theorem aux_lem_5770 {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h : AuxNs890.numberFieldFinrankLogDef_42 (fun _ P m f => ∀ i, aevalDef_11 P m 0 (f i)) A e err) :
    intermediateFieldNumberFieldMvpolyDef_10 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6) :=
  aux_lem_26861 AuxNs6103.aux_lem_8025 AuxNs6103.aux_lem_13526 AuxNs6103.aux_lem_15406
    (aux_lem_6992 aux_lem_293.charpoly) (fun _ _ => aux_lem_23257) A e err h

theorem aux_lem_2013 : auxDef_4764 := by
  have lang := aux_lem_27113
  unfold auxDef_8436 aux_sym_6159.auxDef_9059 at lang
  have h := aux_lem_5770 lang
  beta_reduce at h
  exact h

theorem aux_lem_6020 : auxDef_10001 := aux_lem_22499 aux_lem_293.aux_sym_7738 _ _ AuxNs1303.aux_lem_18685

end aux_sym_5167.AuxNs1827
