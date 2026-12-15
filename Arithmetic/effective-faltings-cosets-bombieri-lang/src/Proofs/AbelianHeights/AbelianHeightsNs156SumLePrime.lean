module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain

open scoped Classical in
private theorem sum_le_of_prime_spectrum_lem_2 {F ι : Type} [Field F] [NumberField F] (Y : Finset ι)
    (f : ι → Finset (HeightOneSpectrum (𝓞 F))) :
    primeSpectrumIdealNormIdealDef_10 (Y.biUnion f) ≤ ∑ y ∈ Y, primeSpectrumIdealNormIdealDef_10 (f y) := by
  classical
  induction Y using Finset.induction_on with
  | empty => simp [primeSpectrumIdealNormIdealDef_10]
  | insert a Y ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (witt_subspace_le_of_prime_spectrum_lem _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_1554 : PrimeSpectrumCardValStruct := by
  classical
  intro F _ _ Y b hY
  refine ⟨Y.biUnion primeSpectrumFinPlaceValDef, ?_, fun v core_arithmetic_eq_lem_15176 y hy hy0 ↦ ?_⟩
  · calc primeSpectrumIdealNormIdealDef_10 (Y.biUnion primeSpectrumFinPlaceValDef)
        ≤ ∑ y ∈ Y, primeSpectrumIdealNormIdealDef_10 (primeSpectrumFinPlaceValDef y) := sum_le_of_prime_spectrum_lem_2 Y primeSpectrumFinPlaceValDef
      _ ≤ ∑ _y ∈ Y, 2 * b :=
        Finset.sum_le_sum fun y hy ↦ (abs_le_lem_1994 y).trans (by linarith [hY y hy])
      _ = 2 * Y.card * b := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · by_contra h
    exact core_arithmetic_eq_lem_15176 (Finset.mem_biUnion.mpr ⟨y, hy, (val_iff_of_prime_spectrum_lem_14 hy0).mpr h⟩)

end Corollaries.AbelianHeightsNs156
