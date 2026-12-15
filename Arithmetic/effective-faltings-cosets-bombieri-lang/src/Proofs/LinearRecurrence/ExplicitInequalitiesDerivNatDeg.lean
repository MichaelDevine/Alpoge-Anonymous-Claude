module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceNs52

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
open Polynomial

namespace LinearRecurrenceNs52

theorem deriv_nat_deg_eq_lem_12 (f : ℤ[X]) :
    Int.castRingHom ℚ (f.resultant (derivative f) f.natDegree (f.natDegree - 1)) =
      (f.map (Int.castRingHom ℚ)).resultant (derivative (f.map (Int.castRingHom ℚ))) := by
  have IsPolyCoeffNatDegLePred6 : (f.map (Int.castRingHom ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  rw [← resultant_map_map, ← derivative_map, natDegree_derivative, IsPolyCoeffNatDegLePred6]

theorem deriv_nat_deg_ne_zero_of_separable_lem (f : ℤ[X]) (hsep : (f.map (Int.castRingHom ℚ)).Separable) :
    f.resultant (derivative f) f.natDegree (f.natDegree - 1) ≠ 0 := by
  intro h
  have h' := deriv_nat_deg_eq_lem_12 f
  rw [h, map_zero] at h'
  exact resultant_ne_zero _ _ hsep h'.symm

end LinearRecurrenceNs52

open LinearRecurrenceNs52 in
theorem linear_recurrence_eq_lem_818 : LinearRecurrenceNs52 := by
  intro f hsep IsPolyCoeffNatDegLePred6
  refine ⟨deriv_nat_deg_ne_zero_of_separable_lem f hsep, ?_⟩
  obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (m := f.natDegree) (n := f.natDegree - 1) f
    (derivative f) le_rfl (natDegree_derivative_le f) (Or.inl (by omega))
  exact ⟨p, q, by rw [mul_comm p, mul_comm q, h]⟩

end Arithmetic2.LinearRecurrenceNs154.ExplicitInequalities
