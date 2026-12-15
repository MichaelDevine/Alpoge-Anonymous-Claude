module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart41
public import Proofs.ArtinGalois.CorollariesAbs282
public import Proofs.AbelianHeights.CorollariesIffPrimeSpectrumPart2
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart9
public import Proofs.AbelianHeights.CorollariesIdealNormIdealPart4

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

theorem finrank_le_lem_274 (h_step_hyp_44922 : PrimeProdZmodStruct) : PrimeSpectrumIdealFinrankStruct := by
  intro F _ _ W p v hΔ hp h_step_hyp_45388 hj mvpoly_poly_supp_mem_lem_114
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  rcases lt_or_ge p 5 with prop_fld_1748 | prop_fld_1748
  · omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hs⟩ := mvpoly_poly_supp_mem_lem_114
  obtain ⟨ρ, hρ, hsum⟩ := prime_spectrum_sum_eq_of_prime_zmod_lem h_step_hyp_44922 W p hΔ (by omega) e he hs
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) W.Δ)
    (by norm_num : 0 < 12)
  obtain ⟨L, _, _, _, _, ι, h_step_hyp_62058, eL, h_step_hyp_24304, mvpoly_poly_coeff_eq_lem_106, h_mem_hyp_3708, hsL⟩ :=
    GaloisZmodPrimeStruct F W p e he.1 hs u
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have h_log_le_hyp_706 : h_step_hyp_62058 ^ 12 = algebraMap F L W.Δ := by
    apply hinj
    rw [map_pow, h_step_hyp_24304, hu, AlgHom.commutes]
  have h_step_hyp_37446 : ∀ c, algebraMap F L (ρ c) = abelianHeightsDef_502 (W.baseChange L) p (eL (IsAbsZmodPropPred12 p c)) := by
    intro c
    apply hinj
    rw [AlgHom.commutes, hρ c, ← mvpoly_poly_coeff_eq_lem_106, abelian_heights_eq_lem_3224 F L (AlgebraicClosure F) W ι p]
  obtain ⟨P, W', e', hD⟩ :=
    abelian_heights_prop_of_prime_spectrum_galois_lem W hΔ p prop_fld_1748 v h_step_hyp_45388 hj h_step_hyp_62058 h_log_le_hyp_706 eL h_mem_hyp_3708 hsL ρ h_step_hyp_37446 (hsum v)
  have h_le_hyp_12202 := abelian_heights_le_lem_1080 hD
  have h_step_hyp_30152 := (finrank_le_of_prime_spectrum_ideal_lem v hp h_step_hyp_45388).2
  have : (p : ℤ) ≤ 144 * (finrank ℚ F : ℤ) + 1 := by omega
  exact_mod_cast this

end Corollaries
