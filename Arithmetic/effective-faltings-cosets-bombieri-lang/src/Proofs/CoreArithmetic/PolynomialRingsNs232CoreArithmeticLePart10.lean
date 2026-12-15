import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticLePart7

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956

private theorem core_arithmetic_le_lem_248 (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ wittSubspaceDef_312 s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem core_arithmetic_le_lem_5664 (s q t : ℕ) : wittSubspaceDef_336 q t ≤ wittSubspaceDef_312 s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

private theorem core_arithmetic_le_lem_4632 (d q l : ℕ) : CoreArithmeticNs156.wittSubspaceDef_748 q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + CoreArithmeticNs156.wittSubspaceDef_62 q + 1) / 2) := by positivity
  have h : 4 ^ ((l + CoreArithmeticNs156.wittSubspaceDef_62 q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold CoreArithmeticNs156.wittSubspaceDef_62; omega)
  unfold CoreArithmeticNs156.wittSubspaceDef_748
  omega

private theorem core_arithmetic_prop_lem_1772 {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    Below 0 y 20 (wittSubspaceDef_772 q s l m) := by
  have n := @core_arithmetic_eq_lem_1576 0 y hy
  have Y : Below 0 y 0 y := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have M : Below 0 y 5 (m + 1) := core_arithmetic_le_lem_2822 hm
  show Below 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.core_arithmetic_le_lem_78 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.core_arithmetic_le_lem_78 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

private theorem core_arithmetic_prop_lem_3432 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    Below 0 y 20 (wittSubspaceDef_410 d q r) := by
  have n := @core_arithmetic_eq_lem_1576 0 y hy
  have Y : Below 0 y 0 y := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have D := Y.core_arithmetic_le_lem_78 hd
  have Q := Y.core_arithmetic_le_lem_78 hq
  have R := Y.core_arithmetic_le_lem_78 hr
  show Below 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

theorem core_arithmetic_le_lem_2232 : IsCoreArithmeticLePred240 := by
  intro d q t hq K
  have hl : 24 ≤ coreArithmeticDef_1816 q t := core_arithmetic_le_lem_248 _ q t hq
  have hr : wittSubspaceDef_336 q t ≤ coreArithmeticDef_1816 q t := core_arithmetic_le_lem_5664 _ q t
  have hy : 20 ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hd : d ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hq' : q ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hl' : coreArithmeticDef_1816 q t ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have O := (core_arithmetic_eq_lem_10482 (le_add_right hy) K.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  have B := (core_arithmetic_eq_lem_11924 (le_add_right hy) O.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  have A := core_arithmetic_prop_lem_1772 (s := CoreArithmeticNs156.wittSubspaceDef_768 q) hy hq' hl' (core_arithmetic_le_lem_4632 d q (coreArithmeticDef_1816 q t))
  have C := core_arithmetic_prop_lem_3432 hy hd hq' (hr.trans hl')
  have n := @core_arithmetic_eq_lem_1576 0 _ hy
  have one : Below 7 (coreArithmeticDef_1282 d q t) 0 1 := core_arithmetic_eq_lem_1576 hy 1
  have two : Below 7 (coreArithmeticDef_1282 d q t) 0 2 := core_arithmetic_eq_lem_1576 hy 2
  have D : Below 0 (coreArithmeticDef_1282 d q t) 0 d := (core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le).core_arithmetic_le_lem_78 hd
  have X := ((n 3).mul A).add ((n 8).mul D)
  have P := (B.add one).mul O.up.up.up.up.up.up
  exact (((((X.up.up.up.up.up.up.up.add (two.mul P)).add one).mul
    C.up.up.up.up.up.up.up).add B).add P).add one |>.mono (by decide)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
