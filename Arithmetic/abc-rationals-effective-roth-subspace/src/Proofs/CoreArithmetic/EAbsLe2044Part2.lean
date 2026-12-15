import Proofs.CoreArithmetic.AbcStatementTowerPart2
import Proofs.PolynomialRings.EConstantH
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210Part2

namespace Arithmetic2.E
open WittSubspaceNs70 AbcStatement

namespace CoreArithmeticNs3956

theorem abs_le_lem_2044 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith

theorem core_arithmetic_le_lem_5722 (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (abs_le_lem_2044 h y c)

theorem core_arithmetic_le_lem_5170 (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (abs_le_lem_2044 h 0 y)

def Below (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)

variable {h y c c' a b : ℕ}

theorem Below.mono (ha : Below h y c a) (hc : c ≤ c') : Below h y c' a :=
  ha.trans (core_arithmetic_le_lem_5722 (h + 2) (Nat.add_le_add_left hc y))
theorem Below.core_arithmetic_le_lem_78 (ha : Below h y c a) (hb : b ≤ a) : Below h y c b := hb.trans ha
theorem core_arithmetic_le_lem_2822 (ha : a ≤ 2 ^ (y + c)) : Below h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (core_arithmetic_le_lem_5170 (h + 1) _))
theorem core_arithmetic_eq_lem_1576 (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : Below h y 0 a :=
  core_arithmetic_le_lem_2822 (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem Below.pow (ha : Below h y c a) (e : ℕ) : Below h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (abs_le_lem_2044 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem Below.mul (ha : Below h y c a) (hb : Below h y c' b) : Below h y (max c c' + 2) (a * b) :=
  (Below.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).core_arithmetic_le_lem_78
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem Below.add (ha : Below h y c a) (hb : Below h y c' b) : Below h y (max c c' + 2) (a + b) := by
  refine (Below.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).core_arithmetic_le_lem_78
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem Below.exp (ha : Below h y c a) : Below (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem Below.up (ha : Below h y c a) : Below (h + 1) y c a := ha.exp.core_arithmetic_le_lem_78 Nat.lt_two_pow_self.le
theorem Below.core_arithmetic_eq_lem_310 (ha : Below (h + 1) y c a) (hb : Below h y c' b) : Below (h + 1) y (max c c' + 2) (a ^ b) :=
  (Below.mul (a := 2 ^ 2 ^ tower h (y + c)) le_rfl hb).exp.core_arithmetic_le_lem_78
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem Below.core_arithmetic_prop_lem_1400 (ha : Below h y c a) : Below h (y + c) 0 a := ha
theorem Below.core_arithmetic_le_lem_3624 (ha : Below h (y + c) c' a) : Below h y (c + c') a := by
  rwa [Below, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : Below h y 0 k)
include hy hk

omit hy hk

theorem abs_le_lem_1944 (S N : ℕ) : CoreArithmeticNs156.coreArithmeticDef_220 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [CoreArithmeticNs156.coreArithmeticDef_220]
  | succ S ih =>
    rw [CoreArithmeticNs156.coreArithmeticDef_220, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [CoreArithmeticNs156.mvpolyPolyDef_420, CoreArithmeticNs156.coreArithmeticDef_220]
    nlinarith

end CoreArithmeticNs3956
open CoreArithmeticNs3956

end Arithmetic2.E
