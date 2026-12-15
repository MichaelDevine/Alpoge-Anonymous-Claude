module
public import Proofs.ArtinGalois.CorollariesDefsPrimeSpectrumIdeal

@[expose] public section

namespace Corollaries

theorem log_height_eq_lem_4 : ArtinGaloisStruct662 := fun _ _ _ x =>
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

end Corollaries
