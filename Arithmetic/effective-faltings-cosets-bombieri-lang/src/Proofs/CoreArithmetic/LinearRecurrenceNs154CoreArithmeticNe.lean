module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154AbsLePred88

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154

theorem core_arithmetic_ne_zero_lem_24 : IsLinearRecurrenceExistsPred36 := by
  intro d Y Z hY h_tot_deg_le_hyp_96 IsConvexMeasureExistsPred82
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by omega
  have hex : ∃ e, e ∣ d ∧ Y < e := ⟨d, dvd_refl d, h_tot_deg_le_hyp_96⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨hed, h_diff_on_diff_hyp_14⟩ := Nat.find_spec hex
  rw [← he] at hed h_diff_on_diff_hyp_14
  refine ⟨e, hed, h_diff_on_diff_hyp_14, ?_⟩
  have he1 : e ≠ 1 := by omega
  set p := e.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime he1
  have hpe : p ∣ e := Nat.minFac_dvd e
  have h_step_hyp_57490 : p ≤ Z :=
    IsConvexMeasureExistsPred82 p (Nat.mem_primeFactors.2 ⟨hpp, hpe.trans hed, core_arithmetic_exists_lem_828⟩)
  have h_step_hyp_9328 : e / p ∣ d := (Nat.div_dvd_of_dvd hpe).trans hed
  have h_val_hyp_308 : e / p < e := Nat.div_lt_self (by omega) hpp.one_lt
  have h_le_hyp_11268 : e / p ≤ Y := by
    by_contra h
    exact Nat.find_min hex (he ▸ h_val_hyp_308) ⟨h_step_hyp_9328, by omega⟩
  calc e = e / p * p := (Nat.div_mul_cancel hpe).symm
    _ ≤ Y * Z := Nat.mul_le_mul h_le_hyp_11268 h_step_hyp_57490

end Arithmetic2.LinearRecurrenceNs154
