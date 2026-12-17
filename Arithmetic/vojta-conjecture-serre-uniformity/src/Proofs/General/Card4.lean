import Proofs.NumberField.NumberFieldDerivationMvpoly22

namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open Fintype (card)

theorem aux_lem_26302 : cardDef_142 := by
  intro F _ 𝒢 σ _ d a c hle hT
  have hinj : Function.Injective 𝒢.T := 𝒢.basis.1.injective
  choose g hg using hT
  have hginj : Function.Injective g := fun i j h => hinj (by rw [← hg i, ← hg j, h])
  have hs : 𝒢.s ≤ card σ * d := by simpa using Fintype.card_le_of_injective g hginj
  have hsq : card σ * d ≤ a ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact ⟨hs.trans hsq, hsq⟩

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
