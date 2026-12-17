module
public import Proofs.Weierstrass.WeierstrassMvpolyMatrix

namespace AuxNs3019

private lemma aux_eq_lem_10949 (A B a b : ℤ) :
    aux_sym_689 A B ![a, b] 0 = a ^ 4 - 2 * A * a ^ 2 * b ^ 2 - 8 * B * a * b ^ 3 + A ^ 2 * b ^ 4 := by
  simp [aux_sym_689]

private lemma aux_eq_lem_3251 (A B a b : ℤ) :
    aux_sym_689 A B ![a, b] 1 = 4 * b * (a ^ 3 + A * a * b ^ 2 + B * b ^ 3) := by
  simp [aux_sym_689]

private lemma aux_lem_28856 (A B a b : ℤ) :
    (12 * a ^ 2 * b + 16 * A * b ^ 3) * aux_sym_689 A B ![a, b] 0 +
      (-3 * a ^ 3 + 5 * A * a * b ^ 2 + 27 * B * b ^ 3) * aux_sym_689 A B ![a, b] 1 =
      4 * aux_sym_2112 A B * b ^ 7 := by
  rw [aux_eq_lem_10949, aux_eq_lem_3251, aux_sym_2112]
  ring

private lemma aux_lem_3045 (A B a b : ℤ) :
    ((12 * A ^ 3 * B + 96 * B ^ 3) * b ^ 3 + (12 * A ^ 4 + 88 * A * B ^ 2) * a * b ^ 2 -
        4 * A ^ 2 * B * a ^ 2 * b + (16 * A ^ 3 + 108 * B ^ 2) * a ^ 3) * aux_sym_689 A B ![a, b] 0 +
      (-(3 * A ^ 5 + 24 * A ^ 2 * B ^ 2) * b ^ 3 + (26 * A ^ 3 * B + 192 * B ^ 3) * a * b ^ 2 +
        (5 * A ^ 4 + 32 * A * B ^ 2) * a ^ 2 * b + A ^ 2 * B * a ^ 3) * aux_sym_689 A B ![a, b] 1 =
      4 * aux_sym_2112 A B * a ^ 7 := by
  rw [aux_eq_lem_10949, aux_eq_lem_3251, aux_sym_2112]
  ring

public theorem aux_lem_18857 : auxDef_9383 := by
  intro A B _ a b hab
  have hU : (Int.gcd (aux_sym_689 A B ![a, b] 0) (aux_sym_689 A B ![a, b] 1) : ℤ) ∣
      aux_sym_689 A B ![a, b] 0 := Int.gcd_dvd_left ..
  have hV : (Int.gcd (aux_sym_689 A B ![a, b] 0) (aux_sym_689 A B ![a, b] 1) : ℤ) ∣
      aux_sym_689 A B ![a, b] 1 := Int.gcd_dvd_right ..
  have ha := aux_lem_3045 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  have hb := aux_lem_28856 A B a b ▸
    dvd_add (dvd_mul_of_dvd_right hU _) (dvd_mul_of_dvd_right hV _)
  obtain ⟨u, v, huv⟩ := hab.pow (m := 7) (n := 7)
  have key : 4 * aux_sym_2112 A B =
      u * (4 * aux_sym_2112 A B * a ^ 7) + v * (4 * aux_sym_2112 A B * b ^ 7) := by
    linear_combination (-(4 * aux_sym_2112 A B)) * huv
  rw [key]
  exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)

end AuxNs3019
