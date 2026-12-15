module
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumFin

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsNs152

open NumberField IsDedekindDomain Real

private theorem fin_place_ideal_norm_eq_of_prime_spectrum_lem_12 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x : F} (hx : x ≠ 0) :
    FinitePlace.mk v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-valPrimeSpectrumDef_6 v x) := by
  have zmodDef_48 : v.valuation F x ≠ 0 := by simpa using hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', valPrimeSpectrumDef_6, neg_neg,
    WithZeroMulInt.toNNReal_neg_apply _ zmodDef_48]
  push_cast
  congr 1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, WithZero.exp k = v.valuation F x := ⟨_, WithZero.exp_log zmodDef_48⟩
  revert zmodDef_48
  rw [← hk]
  intro zmodDef_48
  rfl

theorem witt_subspace_le_lem_448 : PrimeSpectrumFinPlaceStruct := by
  intro F _ _ v x hx
  have hN : 0 ≤ logNorm v := by
    unfold logNorm
    exact Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le)
  rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_12 v hx, Real.posLog, Real.log_zpow, max_mul_of_nonneg _ _ hN,
    zero_mul]
  push_cast
  rfl

end Arithmetic2.AbelianHeightsNs152
