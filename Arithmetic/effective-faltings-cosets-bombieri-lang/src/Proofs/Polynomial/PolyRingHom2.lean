module
public import Proofs.Polynomial.PolyFinsetCard9

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial

namespace AuxNs2155

theorem poly_lem_56 (f : ℤ[X]) :
    Int.castRingHom ℚ (f.resultant (derivative f) f.natDegree (f.natDegree - 1)) =
      (f.map (Int.castRingHom ℚ)).resultant (derivative (f.map (Int.castRingHom ℚ))) := by
  have aux_sym_8921 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative, aux_sym_8921]

theorem poly_ne_zero_lem_3 (f : ℤ[X]) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
  intro h
  have h' := poly_lem_56 f
  rw [h, map_zero] at h'
  exact resultant_ne_zero _ _ hsep h'.symm

end AuxNs2155

open AuxNs2155 in
theorem aux_lem_26917 : AuxNs2155 := by
  intro f hsep aux_sym_8921
  refine ⟨poly_ne_zero_lem_3 f hsep, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1) f
    (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl (by omega))
  exact ⟨p, q, by rw [mul_comm p, mul_comm q, h]⟩

end aux_sym_5167.AuxNs6011.AuxNs3439
