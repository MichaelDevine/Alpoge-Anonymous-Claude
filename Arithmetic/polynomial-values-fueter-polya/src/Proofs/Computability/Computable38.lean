import Proofs.MvPolynomial.MvpolyZmodPrime
import Proofs.WittVector.WittNumberFieldMvpoly12
import Proofs.NumberField.NumberFieldPlaceFinrank22
import Proofs.General.ExpLogSqrt
import Proofs.General.AuxLemmas178

namespace aux_sym_5167.E
open aux_sym_349

def aux_sym_9577 : ℕ → ℕ := aux_decl_1003 aux_sym_5792.aux_decl_896 aux_decl_982
def aux_sym_2105 : ℕ → ℕ → ℕ := auxDef_7946 aux_sym_9577 aux_sym_10515 F.auxDef_4394 AuxNs306.aux_decl_149 AuxNs306.auxDef_1065 AuxNs306.auxDef_11609
def AuxNs187 : ℕ → ℕ := auxDef_11603 aux_sym_2105

def auxDef_13699 : Prop := auxDef_8966 AuxNs306.aux_decl_149 AuxNs306.auxDef_1065 AuxNs306.auxDef_11609

section
variable (hD : zmodPrimeCardDef_2 aux_sym_5792.aux_decl_896) (hP : auxDef_7866 aux_decl_982) (h₁ : auxDef_3851) (h₂ : auxDef_4576) (h₃ : AuxNs5223) (hO : cardDef_132 aux_sym_10515)
  (hF : numberFieldFinrankDef_95 F.auxDef_4394) (hA : primeProdDef_3) (hc : auxDef_13699)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem aux_lem_19359 (d n : ℕ) : aux_sym_4157.aux_sym_6738 d (1 / (n + 1)) (aux_sym_2105 d n) :=
  aux_lem_11868 (aux_lem_9336 hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem aux_lem_30696 (hN : auxDef_8597) (n : ℕ) : aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (AuxNs187 n) :=
  hN n _ (aux_lem_19359 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem of_computable_lem_49 (aux_sym_10316 : Computable aux_sym_5792.aux_decl_896) (aux_sym_519 : computableDef_66) (h_step_42461 : Computable aux_sym_10515) (cF : Computable₂ F.auxDef_4394)
    (cm : Computable AuxNs306.auxDef_1065) (aux_sym_3549 : Computable AuxNs306.auxDef_11609) (hN : auxDef_8597) : aux_sym_4157.computableDef_123 ∧ aux_sym_4157.computableDef_115 :=
  have aux_sym_10311 : Computable₂ aux_sym_2105 := computable_lem_694 _ (aux_sym_519.2 _ _ aux_sym_10316 aux_sym_519.1) h_step_42461 cF cm aux_sym_3549
  ⟨⟨aux_sym_2105, aux_sym_10311, aux_lem_19359 hD hP h₁ h₂ h₃ hO hF hA hc⟩, AuxNs187, computable_lem_120 aux_sym_10311, aux_lem_30696 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end aux_sym_5167.E
