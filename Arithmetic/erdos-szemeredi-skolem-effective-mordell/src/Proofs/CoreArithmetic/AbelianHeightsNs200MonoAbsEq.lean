import Proofs.MatrixLinear.SharpFormPointPolynomialRingsLe
import Proofs.WittSubspace.SharpFormContradictionPlaquetteAnd

namespace Arithmetic2.V.SharpForm.AbelianHeightsNs200
open AbcStatement (tower)

theorem mono_abs_eq_lem_14 (h k x : ℕ) : tower (h + k) x = tower h (tower k x) := by
  induction h with
  | zero => simp [AbcStatement.tower]
  | succ h ih => rw [Nat.add_right_comm, AbcStatement.tower, ih, AbcStatement.tower]

theorem core_arithmetic_le_lem_5722 (h : ℕ) : Monotone (tower h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

theorem core_arithmetic_le_lem_5170 (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

def polynomialRingsDef_48 (g : ℕ) : ℕ := g + 1 + sumDef_256 (g + 1) 1 + sumDef_256 (g + 1) 2

theorem core_arithmetic_le_lem_6780 {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (polynomialRingsDef_48 g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have core_arithmetic_eq_lem_23628 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [polynomialRingsDef_48, sumDef_256, pow_one]
  nlinarith

theorem core_arithmetic_le_lem_2372 {g d : ℕ} (hd : d ≤ g) : wittSubspaceDef_220 (g + d) (2 ^ polynomialRingsDef_48 g) ≤ wittSubspaceDef_714 g := by
  have he := core_arithmetic_le_lem_6780 hd
  unfold wittSubspaceDef_220 wittSubspaceDef_714
  rw [show (5 : ℕ) = 4 + 1 from rfl, mono_abs_eq_lem_14]
  refine core_arithmetic_le_lem_5722 4 ?_
  have hb : (2 ^ polynomialRingsDef_48 g + 1) ^ 4 ≤ 2 ^ (4 * (polynomialRingsDef_48 g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := polynomialRingsDef_48 g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ polynomialRingsDef_48 g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (polynomialRingsDef_48 g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (polynomialRingsDef_48 g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = tower 1 (10 ^ 8 * (g + 1) ^ 3) := rfl

theorem core_arithmetic_le_lem_3302 (g : ℕ) : size (polynomialRingsDef_48 g) ≤ wittSubspaceDef_714 g := by
  have he := core_arithmetic_le_lem_6780 (le_refl g)
  unfold wittSubspaceDef_714
  rw [show (5 : ℕ) = 2 + 3 from rfl, mono_abs_eq_lem_14]
  refine core_arithmetic_le_lem_5722 2 ?_
  exact (show polynomialRingsDef_48 g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (core_arithmetic_le_lem_5170 3 _)

theorem abelian_heights_le_lem_862 (g : ℕ) : g < size (polynomialRingsDef_48 g) :=
  (show g < polynomialRingsDef_48 g by unfold polynomialRingsDef_48; omega).trans_le (abelian_heights_le_lem_18 _)

end Arithmetic2.V.SharpForm.AbelianHeightsNs200
