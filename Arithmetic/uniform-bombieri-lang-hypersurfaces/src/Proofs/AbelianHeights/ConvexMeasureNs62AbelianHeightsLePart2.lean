module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private theorem abelian_heights_le_lem_142 {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) : 0 ≤ valPrimeSpectrumDef_6 w (n : L) := by
  unfold valPrimeSpectrumDef_6
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap,
    Left.nonneg_neg_iff]
  obtain h | h := eq_or_ne (w.intValuation (n : 𝓞 L)) 0
  · rw [h, WithZero.log_zero]
  · exact (WithZero.log_le_iff_le_exp h).2 (by simpa using w.intValuation_le_one _)

theorem abelian_heights_eq_zero_of_prime_spectrum_lem_12 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {x y : ℕ} (hy : y ≠ 0) (h : valPrimeSpectrumDef_6 w ((x : L) * y) = 0) : valPrimeSpectrumDef_6 w (x : L) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valPrimeSpectrumDef_6]
  · have hx' : (x : L) ≠ 0 := Nat.cast_ne_zero.2 hx
    have hy' : (y : L) ≠ 0 := Nat.cast_ne_zero.2 hy
    have hmul : valPrimeSpectrumDef_6 w ((x : L) * y) = valPrimeSpectrumDef_6 w (x : L) + valPrimeSpectrumDef_6 w (y : L) := by
      unfold valPrimeSpectrumDef_6
      rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx')
        ((Valuation.ne_zero_iff _).2 hy'), neg_add]
    rw [hmul] at h
    have := abelian_heights_le_lem_142 w x
    have := abelian_heights_le_lem_142 w y
    omega

end Corollaries.ConvexMeasureNs62
