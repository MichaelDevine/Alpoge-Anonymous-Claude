module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart5

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem val_le_of_prime_spectrum_zmod_lem (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : valPrimeSpectrumDef_6 w (6 * p : L) = 0) (a : F →+* L) (h_step_hyp_29518 : 0 ≤ valPrimeSpectrumDef_6 w (a (jInv W))) (k : Fin 3)
    {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0) : w.valuation L (f.ξ a k v) ≤ 1 := by
  have hj : w.valuation L (a (jInv W)) ≤ 1 := by
    unfold valPrimeSpectrumDef_6 at h_step_hyp_29518
    by_cases h0 : w.valuation L (a (jInv W)) = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at h_step_hyp_29518
      exact h_step_hyp_29518
  exact val_le_of_zmod_lem f.root hw (f.invariant a) hj (f.prop_fld_1828 a) k core_arithmetic_eq_lem_15176

end Corollaries.ConvexMeasureNs62
