module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement

theorem core_arithmetic_prop_lem_3882 {B C : ℕ} (hr : PrimeStruct142) (ho : PrimeStruct52)
    (he : PrimeNormStruct2 B) (hc : PrimeNormStruct B C) : PrimeStruct56 C := by
  intro F _ _ W p T hΔ hp h3 hT hst
  obtain ⟨ρ, hρ⟩ := hr F W p T hp hT hst
  obtain ⟨h0, hw⟩ := ho F W p T ρ hΔ hp h3 hT hρ
  exact hc F p _ ρ hp h3 h0 hw (he F W p T ρ hΔ hp h3 hT hρ)

theorem core_arithmetic_prop_lem_1340 {C : ℕ} (ho : PrimeSpectrumGaloisFinrankStruct2) (hc : PrimeSpectrumPrimeStruct C) :
    GaloisFinrankPrimeStruct C := fun F _ _ W p L hΔ hp h3 hf hg hd hfix =>
  hc F p _ hp (ho F W p L hΔ hp h3 hf hg hd hfix)

theorem core_arithmetic_prop_lem_712 (hs : IsAbelianHeightsLtPred18) (hl : PrimeSpectrumValStruct20)
    (hz : PrimeSpectrumIdealNormIdealStruct12) (hj : AbelianHeightsStruct186) {A : ℕ → ℕ → ℕ} (hA : IsAbelianHeightsEqPred4 A) (d : ℕ) :
    DiscrFinrankAbsStruct10 d (1 / 3600) (A d 3599) := by
  refine hs d _ _ (by norm_num) (by norm_num) ?_ hl hz hj
  have h := hA d 3599
  norm_num at h ⊢
  exact h

theorem core_arithmetic_eq_zero_lem_424 {K : ℕ → ℕ} (hK : IsAbelianHeightsEqPred670 K) (n : ℕ) : 1 ≤ K n := by
  by_contra h
  have h0 : K n = 0 := by omega
  have h2 := hK n 1 1 2 one_pos one_pos (by norm_num) rfl
  rw [h0] at h2
  norm_num at h2

theorem core_arithmetic_prop_lem_1816 (hi : IsAbelianHeightsEqPred164) (hh : IsAbelianHeightsLePred30)
    (hm : IsAbelianHeightsNeZeroPred84) (hg : IsAbelianHeightsLePred20) {K : ℕ → ℕ} (hK : IsAbelianHeightsEqPred670 K) :
    IsAbsNeZeroPred52 (1 / 83) (K 82) := by
  have h1 : (1 : ℝ) ≤ K 82 := by exact_mod_cast core_arithmetic_eq_zero_lem_424 hK 82
  refine hg _ _ (by norm_num) (by norm_num) h1 hm
    (hh _ _ (by norm_num) (by norm_num) h1 (hi _ _ ?_))
  have h := hK 82
  norm_num at h ⊢
  exact h

theorem core_arithmetic_eq_lem_9594 (he : FinrankStruct82) {H : ℕ → ℕ → ℕ}
    (hH : IsArtinGaloisEqPred1404 H) :
    PrimeSpectrumFinrankStruct2 fun d g => IsCoreArithmeticLePred510 d (H d g) := fun F _ _ S g hS j hj =>
  he F _ j (hH F S g hS j hj)

theorem core_arithmetic_eq_lem_16562 (hc : NcardAbsStruct22) {c : ℕ → ℕ → ℕ}
    (he : PrimeSpectrumFinrankStruct2 c) : PrimeSpectrumFinrankNcardStruct fun d g => abelianHeightsDef_528 d (c d g) :=
  fun F _ _ S g hS => (Set.encard_le_encard fun j hj => he F S g hS j hj).trans (hc F _ _)

end Corollaries.AbelianHeightsNs352
