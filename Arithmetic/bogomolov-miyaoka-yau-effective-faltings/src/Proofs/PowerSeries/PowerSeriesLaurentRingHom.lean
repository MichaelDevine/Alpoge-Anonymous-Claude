import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open aux_sym_5167.V PowerSeries

namespace aux_sym_5167.AuxNs5216.AuxNs6766

variable {K E : Type} [Field K] [Field E]

private def powerSeriesLaurentRingHomDef (z : AuxStruct13 K E) : Subring (LaurentSeries K) :=
  (z.A.comap (constantCoeff : PowerSeries K →+* K)).map (HahnSeries.ofPowerSeries ℤ K)

private def powerSeriesLaurentRingHomDef_3 (z : AuxStruct13 K E) : powerSeriesLaurentRingHomDef z →+* E :=
  (z.φ.comp ((constantCoeff : PowerSeries K →+* K).restrict _ z.A fun _ h => h)).comp
    (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm.toRingHom

private def laurentDef_12 (z : AuxStruct13 K E) : AuxStruct13 (LaurentSeries K) E :=
  ⟨powerSeriesLaurentRingHomDef z, powerSeriesLaurentRingHomDef_3 z⟩

private theorem laurent_eq_of_power_series_lem_3 (z : AuxStruct13 K E) (p : PowerSeries K)
    (hp : constantCoeff p ∈ z.A) :
    (p : LaurentSeries K) ∈ (laurentDef_12 z).A ∧
      (laurentDef_12 z).val (p : LaurentSeries K) = z.val (constantCoeff p) := by
  have hmem : HahnSeries.ofPowerSeries ℤ K p ∈ (laurentDef_12 z).A :=
    Subring.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨hmem, ?_⟩
  have hsymm : (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm ⟨_, hmem⟩ = ⟨p, hp⟩ := by
    apply (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).injective
    ext
    simp
  simp only [AuxStruct13.val, hmem, hp, ↓reduceDIte]
  change powerSeriesLaurentRingHomDef_3 z ⟨_, hmem⟩ = _
  simp only [powerSeriesLaurentRingHomDef_3, RingHom.comp_apply]
  congr 1
  ext
  exact congrArg (fun q => constantCoeff (Subtype.val q)) hsymm

private theorem aux_sym_290 (z : AuxStruct13 K E) : z.val 0 = 0 := by
  simp only [AuxStruct13.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

private theorem power_series_laurent_eq_lem_2 (p : PowerSeries K) (h : constantCoeff p ≠ 0) :
    (p : LaurentSeries K)⁻¹ = ((p⁻¹ : PowerSeries K) : LaurentSeries K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, PowerSeries.inv_mul_cancel p h, map_one]

private theorem laurent_eq_zero_of_power_series_lem_3 (z : AuxStruct13 K E) (hz : AuxNs3083 z) (p : PowerSeries K) :
    (p : LaurentSeries K) ∈ (laurentDef_12 z).A ∨
      ((p : LaurentSeries K)⁻¹ ∈ (laurentDef_12 z).A ∧
        (laurentDef_12 z).val (p : LaurentSeries K)⁻¹ = 0) := by
  by_cases hA : constantCoeff p ∈ z.A
  · exact Or.inl (laurent_eq_of_power_series_lem_3 z p hA).1
  obtain ⟨h, h0⟩ := (hz (constantCoeff p)).resolve_left hA
  have hc : constantCoeff p ≠ 0 := by
    rintro hc
    rw [hc] at hA
    exact hA z.A.zero_mem
  have hinv : constantCoeff p⁻¹ ∈ z.A := by rwa [PowerSeries.constantCoeff_inv]
  right
  rw [power_series_laurent_eq_lem_2 p hc]
  refine ⟨(laurent_eq_of_power_series_lem_3 z _ hinv).1, ?_⟩
  rw [(laurent_eq_of_power_series_lem_3 z _ hinv).2, PowerSeries.constantCoeff_inv, h0]

theorem power_series_laurent_eq_lem_10 (z : AuxStruct13 K E) (hz : AuxNs3083 z) :
    ∃ z' : AuxStruct13 (LaurentSeries K) E, AuxNs3083 z' ∧ ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ∈ z.A →
      (p : LaurentSeries K) ∈ z'.A ∧
        z'.val (p : LaurentSeries K) = z.val (PowerSeries.constantCoeff p) := by
  refine ⟨laurentDef_12 z, fun x => ?_, fun p hp => laurent_eq_of_power_series_lem_3 z p hp⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries K) x with ⟨p, rfl⟩ | ⟨q, hq⟩
  · exact laurent_eq_zero_of_power_series_lem_3 z hz p
  by_cases aux_sym_2439 : constantCoeff q = 0
  · have hmem : constantCoeff q ∈ z.A := by
      rw [aux_sym_2439]
      exact z.A.zero_mem
    right
    rw [← hq]
    refine ⟨(laurent_eq_of_power_series_lem_3 z q hmem).1, ?_⟩
    rw [LaurentSeries.coe_algebraMap, (laurent_eq_of_power_series_lem_3 z q hmem).2, aux_sym_2439, aux_sym_290]
  · have hx : x = ((q⁻¹ : PowerSeries K) : LaurentSeries K) := by
      rw [← inv_inv x, ← hq]
      exact power_series_laurent_eq_lem_2 q aux_sym_2439
    rw [hx]
    exact laurent_eq_zero_of_power_series_lem_3 z hz _

end aux_sym_5167.AuxNs5216.AuxNs6766
