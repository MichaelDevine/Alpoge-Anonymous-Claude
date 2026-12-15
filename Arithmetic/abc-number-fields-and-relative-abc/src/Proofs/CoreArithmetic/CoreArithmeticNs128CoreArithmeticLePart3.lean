import Proofs.PolynomialRings.EConstantM
import Proofs.CoreArithmetic.AbcStatementTowerPart2
import Proofs.CoreArithmetic.TowerConstantsCoreArithmetic2768
import Proofs.ConvexMeasure.ConvexMeasureBoxNsMonoEq2Part3
import Proofs.CoreArithmetic.ECoreArithmeticLePart4
import Proofs.PolynomialRings.PolynomialRingsNs1992PolynomialRings1092Part3
import Proofs.PolynomialRings.TowerConstantsCardLe770Part2

namespace Arithmetic2.CoreArithmeticNs128
open E WittSubspaceNs70 E.CoreArithmeticNs3956 PolynomialRingsNs1992
open TowerConstants (core_arithmetic_le_lem_1408)

theorem core_arithmetic_le_lem_4556 {y c y' a : ℕ} (h : Below 0 y c a) (le : y + c ≤ y') : Below 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem core_arithmetic_le_lem_5468 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : Below 0 y 0 a :=
  core_arithmetic_le_lem_2822 (h.trans (Nat.pow_le_pow_right two_pos le))

theorem core_arithmetic_prop_lem_3454 {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : Below 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : Below 0 y 0 K) :
        Below 0 (y + 3 * i + 100) 0 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n := @core_arithmetic_eq_lem_1576 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : Below 0 y 0 (a ^ 2) := core_arithmetic_le_lem_5468 ha hi
  have A : Below 0 y 0 a := b.core_arithmetic_le_lem_78 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := core_arithmetic_le_lem_1408
    (((core_arithmetic_le_lem_1408 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (core_arithmetic_le_lem_1408 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, Below 0 y c z → c ≤ 30 → Below 0 (y + 2 * i + 30) 0 z :=
      fun h hc => core_arithmetic_le_lem_4556 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (core_arithmetic_le_lem_4556 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := core_arithmetic_le_lem_1408 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact core_arithmetic_le_lem_4556 ((((core_arithmetic_le_lem_4556 X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (core_arithmetic_le_lem_4556 Z (by omega))).add
    (core_arithmetic_le_lem_4556 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end Arithmetic2.CoreArithmeticNs128
