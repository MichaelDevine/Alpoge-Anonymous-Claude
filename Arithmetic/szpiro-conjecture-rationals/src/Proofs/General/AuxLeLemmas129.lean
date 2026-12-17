module
public import Proofs.Computability.CoprimeComputableFinset2

@[expose] public section

namespace AuxNs3019.AuxNs2509

private lemma aux_le_lem_3369 (A B : ℤ) : (aux_sym_2112 A B).natAbs ≤ 31 * aux_sym_3874 A B := by
  have hA : A.natAbs ^ 3 ≤ aux_sym_3874 A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ aux_sym_3874 A B := le_max_right _ _
  calc (aux_sym_2112 A B).natAbs ≤ (4 * A ^ 3).natAbs + (27 * B ^ 2).natAbs := Int.natAbs_add_le _ _
    _ = 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 31 * aux_sym_3874 A B := by omega

private lemma aux_le_lem_7283 (p q : ℤ) (hq : q ≠ 0) :
    max ((p : ℚ) / q).num.natAbs ((p : ℚ) / q).den ≤ max p.natAbs q.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using this)

theorem aux_lem_32637 : auxDef_4863 := by
  intro A B hD
  have hA : A.natAbs ^ 3 ≤ aux_sym_3874 A B := le_max_left _ _
  have hnum : (6912 * A ^ 3).natAbs = 6912 * A.natAbs ^ 3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine (aux_le_lem_7283 _ _ hD).trans (max_le ?_ ?_)
  · omega
  · have := aux_le_lem_3369 A B
    omega

end AuxNs3019.AuxNs2509
