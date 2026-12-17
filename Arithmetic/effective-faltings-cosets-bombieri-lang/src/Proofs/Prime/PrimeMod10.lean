module
public import Proofs.Polynomial.PolyPrimeCoprime3

@[expose] public section

namespace aux_sym_5167.AuxNs6011

theorem aux_lem_905 : auxDef_7154 := by
  intro d Y Z hY h_step_53363 aux_sym_5944
  have aux_sym_6653 : d ≠ 0 := by omega
  have hex : ∃ e, e ∣ d ∧ Y < e := ⟨d, dvd_refl d, h_step_53363⟩
  classical
  set e := Nat.find hex with he
  obtain ⟨hed, h_step_20093⟩ := Nat.find_spec hex
  rw [← he] at hed h_step_20093
  refine ⟨e, hed, h_step_20093, ?_⟩
  have he1 : e ≠ 1 := by omega
  set p := e.minFac with hp
  have hpp : p.Prime := Nat.minFac_prime he1
  have hpe : p ∣ e := Nat.minFac_dvd e
  have h_step_50881 : p ≤ Z :=
    aux_sym_5944 p (Nat.mem_primeFactors.2 ⟨hpp, hpe.trans hed, aux_sym_6653⟩)
  have h_step_8192 : e / p ∣ d := (Nat.div_dvd_of_dvd hpe).trans hed
  have h_step_49774 : e / p < e := Nat.div_lt_self (by omega) hpp.one_lt
  have h_step_40341 : e / p ≤ Y := by
    by_contra h
    exact Nat.find_min hex (he ▸ h_step_49774) ⟨h_step_8192, by omega⟩
  calc e = e / p * p := (Nat.div_mul_cancel hpe).symm
    _ ≤ Y * Z := Nat.mul_le_mul h_step_40341 h_step_50881

end aux_sym_5167.AuxNs6011
