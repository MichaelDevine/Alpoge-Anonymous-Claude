import Proofs.NumberField.NumberFieldMvpolyPoly25
import Proofs.MvPolynomial.MvpolyRingHomAevalEq
import Proofs.MvPolynomial.MvpolyEq
import Proofs.MvPolynomial.MvpolyPolyRingHomEq4
import Proofs.MvPolynomial.MvpolyPolyFinsetEq3
import Proofs.NumberField.NumberFieldPolyMatrix6
import Proofs.NumberField.NumberFieldMvpolyPolyEq8

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781
open MvPolynomial NumberField aux_sym_5167.aux_sym_349 aux_sym_5167.AuxNs477

theorem aux_lem_21113 : numberFieldMvpolyPolyDef_9 := by
  intro F _ _ q j G B hq hG hsq aux_sym_3145 hB h_step_36023
  have h_step_15321 : mvpolyAevalDef_6 j G = aux_sym_4519 (j : 𝓞 F) G := rfl
  obtain ⟨hhom, -, -, aux_sym_5060, -⟩ := aux_lem_23338 (𝓞 F) (j : 𝓞 F) G
  have h_step_12763 : Squarefree (map (algebraMap (𝓞 F) F) (mvpolyAevalDef_6 j G)) := by
    rw [h_step_15321, aux_sym_5060, map_natCast]
    exact aux_lem_21898 aux_lem_23338 F _ _ hsq
  exact aux_lem_12696 aux_lem_8237 aux_lem_29395 aux_lem_9778 F q (mvpolyAevalDef_6 j G) B hq (hhom q hG) h_step_12763 aux_sym_3145 hB h_step_36023

end aux_sym_5167.aux_sym_10058.AuxNs781
