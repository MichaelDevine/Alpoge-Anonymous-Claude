module

public import Proofs.PolynomialRings.AbelianHeightsLogNormAbs

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

namespace AbelianHeightsNs168

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem polynomial_rings_prop_lem_1952 {A B : Subalgebra L K} [IsFractionRing A K] (hAB : A ≤ B) :
    IsFractionRing B K := by
  refine IsFractionRing.of_field B K fun z ↦ ?_
  obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion hAB x, Subalgebra.inclusion hAB y, hz.symm⟩

private def polynomialRingsDef_32 (m : AbelianHeightsNs168 L K g) (R : Subalgebra L K) (hR : R.FG)
    (hle : m.ring ≤ R) : AbelianHeightsNs168 L K g :=
  haveI := m.isFractionRing
  { ring := R
    ring_fg := hR
    isFractionRing := polynomial_rings_prop_lem_1952 hle
    coord := fun j ↦ Subalgebra.inclusion hle (m.coord j)
    isTranscendenceBasis := m.isTranscendenceBasis
    coeff := Subalgebra.inclusion hle m.coeff
    coeff_ne_zero := by
      intro h
      apply m.coeff_ne_zero
      exact Subalgebra.inclusion_injective hle (by simpa using h) }

end AbelianHeightsNs168

open AbelianHeightsNs168 in
theorem polynomial_rings_eq_lem_1900 : IsCoeffExistsPred32 := by
  intro g L K _ _ _ m m'
  have hfg : (m.ring ⊔ m'.ring).FG := Subalgebra.FG.sup m.ring_fg m'.ring_fg
  refine ⟨m.polynomialRingsDef_32 _ hfg le_sup_left, m'.polynomialRingsDef_32 _ hfg le_sup_right, le_sup_left,
    fun _ ↦ rfl, rfl, le_sup_right, fun _ ↦ rfl, rfl, rfl⟩

end Arithmetic2.AbelianHeights
