module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumFin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain Real Module AbcStatement Height

theorem abelian_heights_eq_lem_606 : ∀ (_ : PrimeSpectrumLogHeightSumStruct2) (_ : PrimeSpectrumStruct24), PrimeSpectrumLogHeightSumStruct4 := by
  intro h₁ h₂ F _ _ x
  have h := h₁ F x⁻¹
  simpa only [h₂ F, Int.cast_neg, neg_neg, logHeight₁_inv] using h

end Arithmetic2.AbelianHeightsNs152
