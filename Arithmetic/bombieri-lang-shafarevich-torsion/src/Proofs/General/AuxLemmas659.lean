module
public import Proofs.Derivation.DerivationMvpolyPoly27
import Proofs.General.AuxLemmas89
import Proofs.Derivation.DerivationMvpolyFinset2
import Proofs.IntermediateField.IntermediateFieldDerivationFinsetEqZero
import Proofs.General.AuxLemmas97
import Proofs.MvPolynomial.MvpolyPolyAlgHom11
import Proofs.MvPolynomial.MvpolyFinsetCoeff11
import Proofs.Derivation.DerivationMvpolyPoly30
import Proofs.Derivation.DerivationMvpolyFinsetEq3
import Proofs.MvPolynomial.MvpolyFinsetCard10
import Proofs.MvPolynomial.MvpolyLogLe
import Proofs.MvPolynomial.MvpolyLogFinsetLe

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303

theorem aux_sym_10742 : auxDef_12382 := by
  intro h_step_14043 h_step_22883 F _ _ 𝒢 a X L
  have aux_sym_4200 := aux_lem_12644 h_step_14043
  have aux_sym_8159 := aux_lem_14248 h_step_22883
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ aux_sym_996 F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ aux_sym_8563 F 𝒢 X L hX, aux_sym_4200 F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ aux_sym_8159 F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ aux_sym_5104 aux_sym_996 aux_sym_8563 aux_sym_4200 aux_sym_8159 aux_sym_1589
      aux_lem_30563 aux_lem_14966 aux_lem_12353 F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have aux_sym_8036 := aux_sym_1589 F 𝒢 a X L f hR hf
    exact ⟨aux_sym_8036, aux_lem_30563 F 𝒢 X L f hX hf aux_sym_8036⟩
  · intro L' J hD
    refine ⟨(aux_sym_9645 F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (aux_sym_9645 F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (aux_sym_1712 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (aux_sym_1712 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩

end aux_sym_5167.V.AuxNs1303
