module
public import Proofs.AbelianHeights.CorollariesLocalPrimeSpectrumPrimePart3
public import Proofs.CoreArithmetic.CorollariesMatrixZmodMatrixPart3
public import Proofs.AbelianHeights.CorollariesIdealProdExists

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_246 (h_step_hyp_18824 : ArtinGaloisHomogenizeNs) (h_step_hyp_58680 : IsPrimeZmodNeZeroPred4)
    (h_step_hyp_35898 : IsAbelianHeightsEqPred944) (h_step_hyp_12804 : IsAbelianHeightsEqPred252) (h_step_hyp_50236 : PrimeStruct44)
    (hTop : IsPrimeSpectrumEqPred6) : DiscrFinrankPrimeStruct10 :=
  have hL : SchemesCurvesNs854 := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := h_step_hyp_18824 p t hp ht
    exact h_step_hyp_58680 p t N₀ m₀ c F hp ht h
  hTop h_step_hyp_50236 (h_step_hyp_12804 hL) (h_step_hyp_35898 hL).1

def IsCoreArithmeticEqPred1502 : Prop :=
  DiscrFinrankPrimeStruct10 → DiscrFinrankPrimeStruct6 → PrimeStruct100 → PrimeStruct36 →
    FinrankPrimeStruct22 → AbelianHeightsStruct36 → DiscrFinrankPrimeStruct

end Corollaries
