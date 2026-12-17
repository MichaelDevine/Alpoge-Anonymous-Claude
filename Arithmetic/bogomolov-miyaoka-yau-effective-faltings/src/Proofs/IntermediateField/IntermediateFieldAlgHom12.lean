import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank23
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq25

namespace aux_sym_5167.AuxNs6291.AuxNs4657

theorem aux_lem_16184 : auxDef_8908 := by
  intro K Ω _ _ _ _ M E
  refine ⟨fun h_step_33883 hE => ?_, fun _ x hx => ?_⟩
  · let : Algebra M E := (IntermediateField.inclusion h_step_33883).toRingHom.toAlgebra
    have : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : Algebra.EssFiniteType K E := IntermediateField.essFiniteType_iff.mpr hE
    have := AuxNs1302.aux_lem_21857 K M E
    exact IntermediateField.essFiniteType_iff.mp this
  · have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
    obtain ⟨c, hc⟩ := AuxNs1302.alg_hom_mem_lem_12 x hx
    rw [← hc]
    exact c.2

end aux_sym_5167.AuxNs6291.AuxNs4657
