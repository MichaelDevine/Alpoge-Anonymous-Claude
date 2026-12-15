import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Arithmetic2.FixedDegree

def coreArithmeticDef_1638 (T g : ℕ) : ℕ := T * (g + 1) + g + 4

def coreArithmeticDef_686 (T g n : ℕ) : ℕ := g * (g + coreArithmeticDef_1638 T g * (n * g + g + 1) + 1)

def coreArithmeticDef_990 (T g n len : ℕ) : ℕ :=
  ((g + n + g + coreArithmeticDef_1638 T g + 2) * (coreArithmeticDef_686 T g n + 2) ^ len) ^ 10

def IsCoreArithmeticLePred42 (T g n len : ℕ) : ℕ := coreArithmeticDef_990 T g n len ^ 3 + coreArithmeticDef_1638 T g + 2 * g + 4

theorem core_arithmetic_le_lem_3106 (T g n len : ℕ) {a : ℕ} (ha : a < len) :
    coreArithmeticDef_686 T g n * (coreArithmeticDef_686 T g n + 2) ^ a ≤ IsCoreArithmeticLePred42 T g n len := by
  unfold IsCoreArithmeticLePred42 coreArithmeticDef_990
  set H := coreArithmeticDef_686 T g n
  set K := g + n + g + coreArithmeticDef_1638 T g + 2
  set c := (K * (H + 2) ^ len) ^ 10
  have h1 : H * (H + 2) ^ a ≤ (H + 2) ^ len :=
    calc H * (H + 2) ^ a ≤ (H + 2) * (H + 2) ^ a := Nat.mul_le_mul_right _ (by omega)
      _ = (H + 2) ^ (a + 1) := by ring
      _ ≤ (H + 2) ^ len := Nat.pow_le_pow_right (by omega) ha
  have h2 : (H + 2) ^ len ≤ K * (H + 2) ^ len := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : K * (H + 2) ^ len ≤ c := Nat.le_self_pow (by norm_num) _
  have h4 : c ≤ c ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

theorem core_arithmetic_le_lem_4078 (T g n len : ℕ) :
    coreArithmeticDef_990 T g n len + 1 ≤ IsCoreArithmeticLePred42 T g n len := by
  unfold IsCoreArithmeticLePred42
  have h : coreArithmeticDef_990 T g n len ≤ coreArithmeticDef_990 T g n len ^ 3 :=
    Nat.le_self_pow (by norm_num) _
  omega

end Arithmetic2.FixedDegree
