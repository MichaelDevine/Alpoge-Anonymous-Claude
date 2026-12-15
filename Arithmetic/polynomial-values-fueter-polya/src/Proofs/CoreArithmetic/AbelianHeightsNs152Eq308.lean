module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumStruct10

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain

theorem val_eq_lem_308 : ArtinGaloisStruct316 := by
  intro F _ _ v x y hx hy
  unfold valPrimeSpectrumDef_6
  rw [map_mul, WithZero.log_mul ((v.valuation F).ne_zero_iff.mpr hx)
    ((v.valuation F).ne_zero_iff.mpr hy), neg_add]

end Arithmetic2.AbelianHeightsNs152
