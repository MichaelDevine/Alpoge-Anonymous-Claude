module
public import Proofs.MvPolynomial.MvpolyExpLog

@[expose] public section

namespace aux_sym_5167.V.AuxNs1303.AuxNs47

namespace AuxNs5958

private theorem aux_le_lem_1878 {a A : ℕ} (hA : aux_sym_4185 a 3 ≤ A) : 2 * aux_sym_4185 a 1 + 3 ≤ A := by
  have hc : 1000 ≤ aux_sym_4185 a 1 := by simp only [aux_sym_4185, pow_one]; omega
  have h3 : aux_sym_4185 a 3 = aux_sym_4185 a 1 * aux_sym_4185 a 1 * aux_sym_4185 a 1 := by simp only [aux_sym_4185]; ring
  rw [h3] at hA
  have h4 : 3 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 1 * aux_sym_4185 a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : aux_sym_4185 a 1 * aux_sym_4185 a 1 ≤ aux_sym_4185 a 1 * aux_sym_4185 a 1 * aux_sym_4185 a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem aux_eq_lem_5746 (a A L i : ℕ) :
    A * (aux_sym_217 a A L (i + 1) + aux_sym_4185 a 1) = A * (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) + A * (aux_sym_4185 a 1 + 2) := by
  simp only [aux_sym_217]
  ring

private theorem bound {a A L : ℕ} (hA : 2 * aux_sym_4185 a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (aux_sym_217 a A L i + aux_sym_4185 a 1) + A * (aux_sym_4185 a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [aux_sym_217, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * aux_sym_4185 a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [aux_eq_lem_5746]
    have hA2 : 2 ≤ A := by omega
    set z := A * (aux_sym_217 a A L i + aux_sym_4185 a 1)
    set B := A * (aux_sym_4185 a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

end AuxNs5958

theorem aux_lem_11570 : AuxNs5958 := by
  intro a A L n hA hL hn
  have hA' := AuxNs5958.aux_le_lem_1878 hA
  have hb := AuxNs5958.bound hA' hL n
  have hc : n + 1 ≤ aux_sym_4185 a 1 := by
    simp only [aux_sym_4185, pow_one]
    omega
  have : aux_sym_4185 a 1 + 2 ≤ A * (aux_sym_4185 a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end aux_sym_5167.V.AuxNs1303.AuxNs47
