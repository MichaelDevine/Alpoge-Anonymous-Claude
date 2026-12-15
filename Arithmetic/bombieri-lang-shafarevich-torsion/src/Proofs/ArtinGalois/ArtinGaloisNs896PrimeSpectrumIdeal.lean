import Proofs.AbelianHeights.ArtinGaloisNs2322UltraNormLe964
import Proofs.SchemesCurves.SchemesCurvesNs36PointsSpecMap

namespace SchemesCurvesNs36.ArtinGaloisNs896

open NumberField ArtinGaloisNs790 IsDedekindDomain WithZero
variable {K : AlgClosureLoc10} [NumberField K] {w : ArtinGaloisNs2550 K}

theorem prime_spectrum_ideal_val_iff_lem_4 (E : CoreArithmeticNs40 w) : ArtinGaloisNs2322.prime_eventually_lem (E.e.comp (algebraMap K AlgebraicNumbers)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem val_le_lem_2 (E : CoreArithmeticNs40 w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := ArtinGaloisNs2322.val_norm_iff_lem_12 (E.e.comp (algebraMap K AlgebraicNumbers)) (z := a)
  rwa [prime_spectrum_ideal_val_iff_lem_4] at this

theorem prime_spectrum_ideal_val_iff_lem (E : CoreArithmeticNs40 w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := val_le_lem_2 E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end SchemesCurvesNs36.ArtinGaloisNs896
