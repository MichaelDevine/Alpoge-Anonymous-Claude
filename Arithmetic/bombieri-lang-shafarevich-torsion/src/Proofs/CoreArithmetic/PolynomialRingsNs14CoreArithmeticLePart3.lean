module
public import Proofs.PolynomialRings.PolynomialRingsNs14ArtinGalois40

@[expose] public section

namespace Arithmetic2.V.SharpForm.PolynomialRingsNs14

namespace CoreArithmeticNs3482

private theorem core_arithmetic_le_lem_1298 {a A : ℕ} (hA : sumDef_256 a 3 ≤ A) : 2 * sumDef_256 a 1 + 3 ≤ A := by
  have hc : 1000 ≤ sumDef_256 a 1 := by simp only [sumDef_256, pow_one]; omega
  have h3 : sumDef_256 a 3 = sumDef_256 a 1 * sumDef_256 a 1 * sumDef_256 a 1 := by simp only [sumDef_256]; ring
  rw [h3] at hA
  have h4 : 3 * sumDef_256 a 1 ≤ sumDef_256 a 1 * sumDef_256 a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : sumDef_256 a 1 * sumDef_256 a 1 ≤ sumDef_256 a 1 * sumDef_256 a 1 * sumDef_256 a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem core_arithmetic_eq_lem_8964 (a A L i : ℕ) :
    A * (artinGaloisDef_40 a A L (i + 1) + sumDef_256 a 1) = A * (A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)) + A * (sumDef_256 a 1 + 2) := by
  simp only [artinGaloisDef_40]
  ring

private theorem bound {a A L : ℕ} (hA : 2 * sumDef_256 a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (artinGaloisDef_40 a A L i + sumDef_256 a 1) + A * (sumDef_256 a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [artinGaloisDef_40, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * sumDef_256 a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [core_arithmetic_eq_lem_8964]
    have hA2 : 2 ≤ A := by omega
    set z := A * (artinGaloisDef_40 a A L i + sumDef_256 a 1)
    set B := A * (sumDef_256 a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

end CoreArithmeticNs3482

theorem core_arithmetic_eq_lem_8928 : CoreArithmeticNs3482 := by
  intro a A L n hA hL hn
  have hA' := CoreArithmeticNs3482.core_arithmetic_le_lem_1298 hA
  have hb := CoreArithmeticNs3482.bound hA' hL n
  have hc : n + 1 ≤ sumDef_256 a 1 := by
    simp only [sumDef_256, pow_one]
    omega
  have : sumDef_256 a 1 + 2 ≤ A * (sumDef_256 a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end Arithmetic2.V.SharpForm.PolynomialRingsNs14
