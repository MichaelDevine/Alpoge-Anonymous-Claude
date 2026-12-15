import Proofs.PolynomialRings.WittSubspaceNs904PolynomialRingsPred14
import Mathlib.RingTheory.LaurentSeries

noncomputable section

open Arithmetic2.V PowerSeries

namespace Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292

variable {K E : Type} [Field K] [Field E]

private def coreArithmeticDef_1322 (z : CoreArithmeticNs62 K E) : Subring (LaurentSeries K) :=
  (z.A.comap (constantCoeff : PowerSeries K →+* K)).map (HahnSeries.ofPowerSeries ℤ K)

private def injDef_134 (z : CoreArithmeticNs62 K E) : coreArithmeticDef_1322 z →+* E :=
  (z.φ.comp ((constantCoeff : PowerSeries K →+* K).restrict _ z.A fun _ h => h)).comp
    (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm.toRingHom

private def coreArithmeticDef_1468 (z : CoreArithmeticNs62 K E) : CoreArithmeticNs62 (LaurentSeries K) E :=
  ⟨coreArithmeticDef_1322 z, injDef_134 z⟩

private theorem core_arithmetic_mem_lem_1066 (z : CoreArithmeticNs62 K E) (p : PowerSeries K)
    (hp : constantCoeff p ∈ z.A) :
    (p : LaurentSeries K) ∈ (coreArithmeticDef_1468 z).A ∧
      (coreArithmeticDef_1468 z).val (p : LaurentSeries K) = z.val (constantCoeff p) := by
  have hmem : HahnSeries.ofPowerSeries ℤ K p ∈ (coreArithmeticDef_1468 z).A :=
    Subring.mem_map.2 ⟨p, hp, rfl⟩
  refine ⟨hmem, ?_⟩
  have hsymm : (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).symm ⟨_, hmem⟩ = ⟨p, hp⟩ := by
    apply (Subring.equivMapOfInjective _ (HahnSeries.ofPowerSeries ℤ K)
      HahnSeries.ofPowerSeries_injective).injective
    ext
    simp
  simp only [CoreArithmeticNs62.val, hmem, hp, ↓reduceDIte]
  change injDef_134 z ⟨_, hmem⟩ = _
  simp only [injDef_134, RingHom.comp_apply]
  congr 1
  ext
  exact congrArg (fun q => constantCoeff (Subtype.val q)) hsymm

private theorem artin_galois_eq_zero_lem_6 (z : CoreArithmeticNs62 K E) : z.val 0 = 0 := by
  simp only [CoreArithmeticNs62.val, z.A.zero_mem, ↓reduceDIte]
  exact map_zero z.φ

private theorem core_arithmetic_eq_lem_260 (p : PowerSeries K) (h : constantCoeff p ≠ 0) :
    (p : LaurentSeries K)⁻¹ = ((p⁻¹ : PowerSeries K) : LaurentSeries K) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← map_mul, PowerSeries.inv_mul_cancel p h, map_one]

private theorem core_arithmetic_eq_zero_lem_814 (z : CoreArithmeticNs62 K E) (hz : CoreArithmeticNs1794 z) (p : PowerSeries K) :
    (p : LaurentSeries K) ∈ (coreArithmeticDef_1468 z).A ∨
      ((p : LaurentSeries K)⁻¹ ∈ (coreArithmeticDef_1468 z).A ∧
        (coreArithmeticDef_1468 z).val (p : LaurentSeries K)⁻¹ = 0) := by
  by_cases hA : constantCoeff p ∈ z.A
  · exact Or.inl (core_arithmetic_mem_lem_1066 z p hA).1
  obtain ⟨h, h0⟩ := (hz (constantCoeff p)).resolve_left hA
  have hc : constantCoeff p ≠ 0 := by
    rintro hc
    rw [hc] at hA
    exact hA z.A.zero_mem
  have hinv : constantCoeff p⁻¹ ∈ z.A := by rwa [PowerSeries.constantCoeff_inv]
  right
  rw [core_arithmetic_eq_lem_260 p hc]
  refine ⟨(core_arithmetic_mem_lem_1066 z _ hinv).1, ?_⟩
  rw [(core_arithmetic_mem_lem_1066 z _ hinv).2, PowerSeries.constantCoeff_inv, h0]

theorem core_arithmetic_mem_lem_1112 (z : CoreArithmeticNs62 K E) (hz : CoreArithmeticNs1794 z) :
    ∃ z' : CoreArithmeticNs62 (LaurentSeries K) E, CoreArithmeticNs1794 z' ∧ ∀ p : PowerSeries K,
      PowerSeries.constantCoeff p ∈ z.A →
      (p : LaurentSeries K) ∈ z'.A ∧
        z'.val (p : LaurentSeries K) = z.val (PowerSeries.constantCoeff p) := by
  refine ⟨coreArithmeticDef_1468 z, fun x => ?_, fun p hp => core_arithmetic_mem_lem_1066 z p hp⟩
  rcases ValuationRing.isInteger_or_isInteger (PowerSeries K) x with ⟨p, rfl⟩ | ⟨q, hq⟩
  · exact core_arithmetic_eq_zero_lem_814 z hz p
  by_cases polynomial_rings_eq_lem_1442 : constantCoeff q = 0
  · have hmem : constantCoeff q ∈ z.A := by
      rw [polynomial_rings_eq_lem_1442]
      exact z.A.zero_mem
    right
    rw [← hq]
    refine ⟨(core_arithmetic_mem_lem_1066 z q hmem).1, ?_⟩
    rw [LaurentSeries.coe_algebraMap, (core_arithmetic_mem_lem_1066 z q hmem).2, polynomial_rings_eq_lem_1442, artin_galois_eq_zero_lem_6]
  · have hx : x = ((q⁻¹ : PowerSeries K) : LaurentSeries K) := by
      rw [← inv_inv x, ← hq]
      exact core_arithmetic_eq_lem_260 q polynomial_rings_eq_lem_1442
    rw [hx]
    exact core_arithmetic_eq_zero_lem_814 z hz _

end Arithmetic2.WittSubspaceNs904.PolynomialRingsNs2292
