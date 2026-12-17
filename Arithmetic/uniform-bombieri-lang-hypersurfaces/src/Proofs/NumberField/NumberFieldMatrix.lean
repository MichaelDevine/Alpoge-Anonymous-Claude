module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField8
import Proofs.Weierstrass.WeierstrassNumberFieldRingHomEqZero
import Proofs.Weierstrass.WeierstrassNumberFieldMatrixExists
import Proofs.Weierstrass.WeierstrassNumberFieldMatrix16

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem aux_lem_32946 : auxDef_7911 := by
  intro F _ _ W p _ _ h
  obtain ⟨hΔ, h_step_35176, -, hN⟩ := h
  obtain ⟨L, _, _, ⟨f⟩⟩ := number_field_exists_of_weierstrass_prime_lem W p hΔ
  exact ⟨L, inferInstance, inferInstance,
    f.aux_nonempty_lem_59 ⟨ne_zero_of_weierstrass_number_field_lem_2 hΔ h_step_35176, ne_of_weierstrass_number_field_lem hΔ h_step_35176⟩ hN⟩

end AuxNs3019.AuxNs273
