module
public import Proofs.WittSubspace.CorollariesAbelianHeights798

namespace Corollaries

private lemma core_arithmetic_eq_lem_16952 (A B a b : ℤ) :
    wittSubspaceDef_58 A B ![a, b] 0 = a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4 := by
  simp [wittSubspaceDef_58]

private lemma core_arithmetic_eq_lem_4832 (A B a b : ℤ) :
    wittSubspaceDef_58 A B ![a, b] 1 = 4 * b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by
  simp [wittSubspaceDef_58]

private lemma core_arithmetic_eq_lem_22334 (A B a b : ℤ) :
    (12 * a ^ 2 * b + 16 * A * b ^ 3) * wittSubspaceDef_58 A B ![a, b] 0 +
      (-3 * a ^ 3 + 5 * A * a * b ^ 2 + 27 * B * b ^ 3) * wittSubspaceDef_58 A B ![a, b] 1 =
      4 * wittSubspaceDef_222 A B * b ^ 7 := by
  rw [core_arithmetic_eq_lem_16952, core_arithmetic_eq_lem_4832, wittSubspaceDef_222]
  ring

private lemma core_arithmetic_eq_lem_2232 (A B a b : ℤ) :
    ((12 * A ^ 3 * B + 96 * B ^ 3) * b ^ 3 + (12 * A ^ 4 + 88 * A * B ^ 2) * a * b ^ 2 -
        4 * A ^ 2 * B * a ^ 2 * b + (16 * A ^ 3 + 108 * B ^ 2) * a ^ 3) * wittSubspaceDef_58 A B ![a, b] 0 +
      (-(3 * A ^ 5 + 24 * A ^ 2 * B ^ 2) * b ^ 3 + (26 * A ^ 3 * B + 192 * B ^ 3) * a * b ^ 2 +
        (5 * A ^ 4 + 32 * A * B ^ 2) * a ^ 2 * b + A ^ 2 * B * a ^ 3) * wittSubspaceDef_58 A B ![a, b] 1 =
      4 * wittSubspaceDef_222 A B * a ^ 7 := by
  rw [core_arithmetic_eq_lem_16952, core_arithmetic_eq_lem_4832, wittSubspaceDef_222]
  ring

public theorem core_arithmetic_dvd_lem_94 : IsCoprimeNeZeroPred2 := by
  intro A B _ a b hab
  have hU : (Int.gcd (wittSubspaceDef_58 A B ![a, b] 0) (wittSubspaceDef_58 A B ![a, b] 1) : ℤ) ∣
      wittSubspaceDef_58 A B ![a, b] 0 := Int.gcd_dvd_left ..
  have hV : (Int.gcd (wittSubspaceDef_58 A B ![a, b] 0) (wittSubspaceDef_58 A B ![a, b] 1) : ℤ) ∣
      wittSubspaceDef_58 A B ![a, b] 1 := Int.gcd_dvd_right ..
  have ha := core_arithmetic_eq_lem_2232 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  have hb := core_arithmetic_eq_lem_22334 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  obtain ⟨u, v, huv⟩ := hab.pow (m := 7) (n := 7)
  have key : 4 * wittSubspaceDef_222 A B =
      u * (4 * wittSubspaceDef_222 A B * a ^ 7) + v * (4 * wittSubspaceDef_222 A B * b ^ 7) := by
    linear_combination (-(4 * wittSubspaceDef_222 A B)) * huv
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

end Corollaries
