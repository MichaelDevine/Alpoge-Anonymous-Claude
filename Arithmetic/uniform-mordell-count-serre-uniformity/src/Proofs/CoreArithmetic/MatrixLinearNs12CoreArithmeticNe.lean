module
public import Proofs.ArtinGalois.MatrixLinearNs12GaloisPrimeStruct2
public import Proofs.AbelianHeights.CorollariesLe128Part2

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries IsDedekindDomain NumberField Real

theorem core_arithmetic_ne_zero_lem_520 : PrimeSpectrumPrimeValStruct30 := by
  intro F _ _ x p hp log_height_le_lem_26
  refine AbelianHeightsNs462.abelian_heights_le_of_prime_spectrum_val_lem_14 x hp.one_lt.le fun w hw hwp => log_height_le_lem_26 w hwp ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hw
  have h := (Arithmetic2.AbelianHeightsNs152.val_ne_zero_lem_82 F w x hx).1
  by_contra hneg
  exact (not_le.mpr hw) (h.mpr (not_lt.mp hneg))

end Arithmetic2.Variants.MatrixLinearNs12
