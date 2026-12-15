module

public import Proofs.ArtinGalois.AbelianHeightsNs352ArtinGalois574

@[expose] public section

namespace Corollaries.AbelianHeightsNs352

open AbcStatement WeierstrassCurve

private lemma abelian_heights_eq_of_coprime_lem {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    abelianHeightsDef_422 W = naturalRadical W.Δ.natAbs := by
  unfold abelianHeightsDef_422 prodDef_90 naturalRadical
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_not_hyp_16 : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_not_hyp_16 hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma abelian_heights_le_lem_140 {n : ℕ} (hn : n ≠ 0) : naturalRadical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

theorem abelian_heights_eq_lem_2018 : IsArtinGaloisEqPred1218 := by
  intro M hM W p hΔ hcop hN hp h_le_hyp_10920
  by_contra h_eq_hyp_6070
  obtain ⟨-, h_sum_hyp_274⟩ := hM W p hΔ hcop hp h_le_hyp_10920 h_eq_hyp_6070
  rw [abelian_heights_eq_of_coprime_lem hcop] at hN
  have := abelian_heights_le_lem_140 (Int.natAbs_ne_zero.mpr hΔ)
  omega

end Corollaries.AbelianHeightsNs352
