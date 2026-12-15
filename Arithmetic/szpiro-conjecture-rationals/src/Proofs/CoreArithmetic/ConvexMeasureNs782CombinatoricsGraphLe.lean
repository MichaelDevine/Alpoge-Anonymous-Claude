module
public import Proofs.CoreArithmetic.ConvexMeasureNs782CoprimeNeZero

@[expose] public section

namespace Corollaries.ConvexMeasureNs782

private lemma combinatorics_graph_le_lem_962 (A B : ℤ) : (wittSubspaceDef_222 A B).natAbs ≤ 31 * artin_galois_eq_lem_3504 A B := by
  have hA : A.natAbs ^ 3 ≤ artin_galois_eq_lem_3504 A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ artin_galois_eq_lem_3504 A B := le_max_right _ _
  calc (wittSubspaceDef_222 A B).natAbs ≤ (4 * A ^ 3).natAbs + (27 * B ^ 2).natAbs := Int.natAbs_add_le _ _
    _ = 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
    _ ≤ 31 * artin_galois_eq_lem_3504 A B := by omega

private lemma mvpoly_poly_log_height_exists_lem_10 (p q : ℤ) (hq : q ≠ 0) :
    max ((p : ℚ) / q).num.natAbs ((p : ℚ) / q).den ≤ max p.natAbs q.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine max_le_max ?_ ?_
  · rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd p hq) hp
  · have := Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd p q)
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hq) (by simpa using this)

theorem core_arithmetic_le_lem_6672 : IsCoreArithmeticNeZeroPred18 := by
  intro A B hD
  have hA : A.natAbs ^ 3 ≤ artin_galois_eq_lem_3504 A B := le_max_left _ _
  have hnum : (6912 * A ^ 3).natAbs = 6912 * A.natAbs ^ 3 := by
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine (mvpoly_poly_log_height_exists_lem_10 _ _ hD).trans (max_le ?_ ?_)
  · omega
  · have := combinatorics_graph_le_lem_962 A B
    omega

end Corollaries.ConvexMeasureNs782
