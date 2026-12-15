module
public import Proofs.ArtinGalois.CorollariesLogHeightDiscr
public import Proofs.WittSubspace.CorollariesIdealNormIdeal
public import Proofs.AbelianHeights.CorollariesLogHeightFinrankPart3

@[expose] public section

namespace Corollaries

open AbcStatement

theorem core_arithmetic_prop_lem_236 (hN : IsAbelianHeightsEqPred818) (hG : IsArtinGaloisEqPred1238) :
    IsArtinGaloisEqPred742 :=
  hG _ hN

theorem core_arithmetic_lt_lem_546 (B : ℕ → ℕ → ℕ) (d : ℕ) : 0 < sumDef_58 B d :=
  Nat.mul_pos d.succ_pos (Nat.succ_pos _)

theorem core_arithmetic_prop_lem_3624 (hN : IsAbelianHeightsEqPred818) (hG : IsArtinGaloisEqPred1238)
    (hF : IsArtinGaloisLtPred12) (hD : IsArtinGaloisEqPred408) :
    IsArtinGaloisEqPred282 := fun A C hA hC ↦
  hD _ abelian_heights_eq_lem_1534 (hF A C _ (core_arithmetic_lt_lem_546 _) prime_spectrum_ideal_norm_ideal_le_lem_14 hC
    (core_arithmetic_prop_lem_236 hN hG) hA)

theorem core_arithmetic_prop_lem_1856 (hN : IsAbelianHeightsEqPred818) (hG : IsArtinGaloisEqPred1238)
    (hF : IsArtinGaloisLtPred12) (hD : IsArtinGaloisEqPred8) : IsArtinGaloisEqPred48 :=
  fun A C hA hC ↦ hD _ (hF A C _ (core_arithmetic_lt_lem_546 _) prime_spectrum_ideal_norm_ideal_le_lem_14 hC
    (core_arithmetic_prop_lem_236 hN hG) hA)

end Corollaries
