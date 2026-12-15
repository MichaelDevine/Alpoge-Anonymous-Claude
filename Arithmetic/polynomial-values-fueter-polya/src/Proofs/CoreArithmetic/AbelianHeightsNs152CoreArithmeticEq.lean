module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumFin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain

theorem core_arithmetic_eq_lem_6854 : PrimeSpectrumStruct24 := by
  intro F _ _ v x
  unfold valPrimeSpectrumDef_6
  rw [map_inv₀, WithZero.log_inv, neg_neg]

end Arithmetic2.AbelianHeightsNs152
