module
public import Proofs.AbelianHeights.CorollariesAbsNeZero
public import Proofs.AbelianHeights.CorollariesLt236

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

theorem abelian_heights_le_lem_1080 (hD : PrimeSpectrumPrimeStruct2 p v P u W e ρ) :
    (p : ℤ) ≤ 24 * valPrimeSpectrumDef_6 v (p : F) + 1 := by
  classical
  by_cases h : ∃ σ ∈ primeSpectrumDef_48 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  · have h₁ := abelian_heights_le_of_zmod_lem hD h
    have h₂ := hD.abelian_heights_lt_of_prime_spectrum_val_lem_2
    omega
  · refine abelian_heights_le_lem_1122 hD fun σ hσ hu a => ?_
    obtain ⟨c, hc0, hc⟩ := hD.scalar σ hσ hu
    rw [hc a]
    by_cases h1 : c = 1
    · rw [h1, one_smul]
    by_cases hm1 : c = -1
    · rw [hm1, neg_one_smul, map_neg, Affine.Point.xRep_neg]
    exact absurd ⟨σ, hσ, hu, c, hc0, h1, hm1, hc⟩ h

end Corollaries
