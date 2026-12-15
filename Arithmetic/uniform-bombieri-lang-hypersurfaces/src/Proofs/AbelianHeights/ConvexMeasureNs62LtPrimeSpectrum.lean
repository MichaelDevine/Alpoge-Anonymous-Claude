module
public import Proofs.AbelianHeights.ConvexMeasureNs62LePrimeSpectrum

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem val_lt_of_prime_spectrum_lem_16 (f : Frame W p L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : valPrimeSpectrumDef_6 w (6 * p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (h_step_hyp_29518 : 0 ≤ valPrimeSpectrumDef_6 w (a (jInv W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (k : Fin 3) {v : Fin 2 → ZMod p}
    (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    w.valuation L (f.ξ ((s : L →+* L).comp a) k (f.S s a *ᵥ v) - f.ξ a k v) < 1 := by
  have h := hs _ (val_le_of_prime_spectrum_zmod_lem f w hw a h_step_hyp_29518 k core_arithmetic_eq_lem_15176)
  rwa [f.core_arithmetic_eq_lem_24108] at h

end Corollaries.ConvexMeasureNs62
