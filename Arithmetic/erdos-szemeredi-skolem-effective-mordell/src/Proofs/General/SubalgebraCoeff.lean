module

public import Proofs.Measure.MeasureIntermediateFieldNumberField3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

namespace AuxNs1953

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem of_subalgebra_lem_56 {A B : Subalgebra L K} [IsFractionRing A K] (hAB : A ≤ B) :
    IsFractionRing B K := by
  refine IsFractionRing.of_field B K fun z ↦ ?_
  obtain ⟨x, y, -, hz⟩ := IsFractionRing.div_surjective (A := A) z
  exact ⟨Subalgebra.inclusion hAB x, Subalgebra.inclusion hAB y, hz.symm⟩

private def auxDef_178 (m : AuxNs1953 L K g) (R : Subalgebra L K) (hR : R.FG)
    (hle : m.ring ≤ R) : AuxNs1953 L K g :=
  haveI := m.isFractionRing
  { ring := R
    fld_143 := hR
    isFractionRing := of_subalgebra_lem_56 hle
    coord := fun j ↦ Subalgebra.inclusion hle (m.coord j)
    isTranscendenceBasis := m.isTranscendenceBasis
    coeff := Subalgebra.inclusion hle m.coeff
    coeff_ne_zero := by
      intro h
      apply m.coeff_ne_zero
      exact Subalgebra.inclusion_injective hle (by simpa using h) }

end AuxNs1953

open AuxNs1953 in
theorem aux_lem_8815 : coeffDef_41 := by
  intro g L K _ _ _ m m'
  have hfg : (m.ring ⊔ m'.ring).FG := Subalgebra.FG.sup m.fld_143 m'.fld_143
  refine ⟨m.auxDef_178 _ hfg le_sup_left, m'.auxDef_178 _ hfg le_sup_right, le_sup_left,
    fun _ ↦ rfl, rfl, le_sup_right, fun _ ↦ rfl, rfl, rfl⟩

end aux_sym_5167.aux_sym_6953
