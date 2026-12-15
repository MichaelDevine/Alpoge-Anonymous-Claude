module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCombinatoricsGraph596

@[expose] public section

namespace ArtinDedekindLSeries

open scoped Classical

open Module


theorem card_ne_zero_lem_48 : RepFinrankCardStruct := by
  intro G _ _ V _ _ _ ρ
  have coeff_ne_zero_of_val_lem : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  letI : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero coeff_ne_zero_of_val_lem
  rw [← (Representation.isProj_averageMap ρ).trace, Nat.card_eq_fintype_card]
  simp [Representation.character, Representation.averageMap, GroupAlgebra.average,
    _root_.map_sum]

end ArtinDedekindLSeries
