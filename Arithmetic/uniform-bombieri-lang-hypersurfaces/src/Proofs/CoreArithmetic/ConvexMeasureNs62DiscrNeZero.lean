module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.WittSubspace.ConvexMeasureNs62PadicIdealNorm
public import Proofs.WittSubspace.ConvexMeasureNs62WittSubspaceLe

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open NumberField Module Real

theorem discr_ne_zero_lem_4 : DiscrFinrankAbsStruct2 := by
  intro F _ _
  have hN : (discr F).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (discr_ne_zero F)
  have key := witt_subspace_le_of_padic_val_prime_lem hN fun l hl => by
    rw [← absNorm_differentIdeal F (𝓞 F)]
    exact padic_val_ideal_norm_le_of_prime_lem_2 hl
  have habs : |(discr F : ℝ)| = ((discr F).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [habs]
  exact key

end Corollaries.ConvexMeasureNs62
