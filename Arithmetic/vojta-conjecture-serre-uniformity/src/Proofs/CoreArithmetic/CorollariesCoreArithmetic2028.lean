module

public import Proofs.AbelianHeights.CorollariesAbelianHeightsStruct68

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_2028 (hr : PrimeStruct142) (ho : PrimeStruct52) (he : IsPrimeNormExistsPred10)
    (hc : IsPrimeNormExistsPred6) : IsPrimeExistsPred96 := by
  obtain ⟨B, hB⟩ := he
  obtain ⟨C, hC⟩ := hc B
  refine ⟨C, fun F _ _ W p T hΔ hp h3 hT hst => ?_⟩
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hC F p _ ρ hp h3 h0 hw (hB F W p T ρ hΔ hp h3 hT hρ)

theorem core_arithmetic_eq_lem_10930 (ho : PrimeSpectrumGaloisFinrankStruct2) (hc : IsPrimeSpectrumPrimeExistsPred) : IsGaloisFinrankPrimeExistsPred := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
    hC F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)⟩

end Corollaries
