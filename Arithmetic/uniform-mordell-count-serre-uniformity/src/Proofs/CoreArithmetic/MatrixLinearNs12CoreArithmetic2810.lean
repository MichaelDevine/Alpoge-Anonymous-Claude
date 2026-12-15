module
public import Proofs.ArtinGalois.MatrixLinearNs12GaloisPrimeStruct2

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries

theorem core_arithmetic_prop_lem_2810 (h_step_hyp_59630 : PrimeSpectrumPrimeValStruct2) (h_integral_hyp_2 : PrimeSpectrumPrimeValStruct30)
    (h_eq_hyp_496 : PrimeSpectrumPrimeValStruct12) : PrimeSpectrumPrimeValStruct20 :=
  fun F _ _ W p hΔ hp h_le_hyp_12504 hN =>
    ⟨h_integral_hyp_2 F (jInv W) p hp (h_step_hyp_59630 F W p hΔ hp h_le_hyp_12504 hN), h_eq_hyp_496 F W p hΔ hp h_le_hyp_12504 hN⟩

end Arithmetic2.Variants.MatrixLinearNs12
