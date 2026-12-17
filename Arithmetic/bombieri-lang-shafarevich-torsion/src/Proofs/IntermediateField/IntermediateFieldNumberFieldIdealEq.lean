import Proofs.NumberField.NumberFieldValuationPadicLt
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs372.aux_sym_3065

open NumberField AuxNs1944 IsDedekindDomain WithZero
variable {K : AuxStruct297} [NumberField K] {w : AuxNs5604 K}

theorem aux_eq_lem_15088 (E : AuxNs79 w) : AuxNs5077.aux_decl_50 (E.e.comp (algebraMap K aux_sym_4014)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem aux_lem_351 (E : AuxNs79 w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := AuxNs5077.norm_iff_lem_20 (E.e.comp (algebraMap K aux_sym_4014)) (z := a)
  rwa [aux_eq_lem_15088] at this

theorem aux_lem_219 (E : AuxNs79 w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := aux_lem_351 E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end AuxNs372.aux_sym_3065
