import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticNs2616
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticLePart2

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 Arithmetic2.E.CoreArithmeticNs3956 Arithmetic2.TowerConstants

namespace CoreArithmeticNs3044

theorem core_arithmetic_le_lem_2700 {h y y' c a : ℕ} (ha : Below h y c a) (hy : y ≤ y') : Below h y' c a :=
  ha.trans (core_arithmetic_le_lem_5722 (h + 2) (Nat.add_le_add_right hy c))

theorem core_arithmetic_le_lem_248 (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ wittSubspaceDef_312 s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem core_arithmetic_le_lem_5664 (s q t : ℕ) : wittSubspaceDef_336 q t ≤ wittSubspaceDef_312 s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem core_arithmetic_le_lem_4632 (d q l : ℕ) : CoreArithmeticNs156.wittSubspaceDef_748 q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + CoreArithmeticNs156.wittSubspaceDef_62 q + 1) / 2) := by positivity
  have h : 4 ^ ((l + CoreArithmeticNs156.wittSubspaceDef_62 q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold CoreArithmeticNs156.wittSubspaceDef_62; omega)
  unfold CoreArithmeticNs156.wittSubspaceDef_748
  omega

theorem core_arithmetic_prop_lem_1772 {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    Below 0 y 20 (wittSubspaceDef_772 q s l m) := by
  have n := @core_arithmetic_eq_lem_1576 0 y hy
  have Y : Below 0 y 0 y := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have M : Below 0 y 5 (m + 1) := core_arithmetic_le_lem_2822 hm
  show Below 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.core_arithmetic_le_lem_78 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.core_arithmetic_le_lem_78 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

theorem core_arithmetic_prop_lem_3432 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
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

end CoreArithmeticNs3044

open CoreArithmeticNs3044 in
theorem core_arithmetic_le_lem_6678 : CoreArithmeticNs3044 := by
  intro d q t hq _ ha K
  have hl : 24 ≤ coreArithmeticDef_1816 q t := core_arithmetic_le_lem_248 _ q t hq
  have hr : wittSubspaceDef_336 q t ≤ coreArithmeticDef_1816 q t := core_arithmetic_le_lem_5664 _ q t
  have hy : 20 ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hd : d ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hq' : q ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hl' : coreArithmeticDef_1816 q t ≤ coreArithmeticDef_1282 d q t := by unfold coreArithmeticDef_1282; omega
  have hy' : 20 ≤ 4 * coreArithmeticDef_1282 d q t + 130 := by omega
  have hb : coreArithmeticDef_1282 d q t ≤ 4 * coreArithmeticDef_1282 d q t + 130 := by omega
  have ha' : polynomialRingsDef_356 d q t ^ 4 ≤ 2 ^ (4 * coreArithmeticDef_1282 d q t + 130) :=
    ha.trans (Nat.pow_le_pow_right two_pos (by omega))
  have O := core_arithmetic_le_lem_2700 (core_arithmetic_eq_lem_10482 (le_add_right hy) K.core_arithmetic_prop_lem_1400).core_arithmetic_prop_lem_1400 (by omega :
    coreArithmeticDef_1282 d q t + (100 + 30) ≤ 4 * coreArithmeticDef_1282 d q t + 130)
  have J := core_arithmetic_prop_lem_450 hy' ha' O
  have n := @core_arithmetic_eq_lem_1576 1 _ hy'
  have Q := (J.add (n 1)).mul O
  have A := core_arithmetic_le_lem_2700 (core_arithmetic_prop_lem_1772 (s := CoreArithmeticNs156.wittSubspaceDef_768 q) hy hq' hl'
    (core_arithmetic_le_lem_4632 d q (coreArithmeticDef_1816 q t))).up hb
  have C := core_arithmetic_le_lem_2700 (core_arithmetic_prop_lem_3432 hy hd hq' (hr.trans hl')).up hb
  have D : Below 1 (4 * coreArithmeticDef_1282 d q t + 130) 0 d :=
    (core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le).core_arithmetic_le_lem_78 (hd.trans hb)
  have X := ((n 3).mul A).add ((n 8).mul D)
  exact ((((((X.add ((n 2).mul Q)).add (n 1)).mul C).add J).add Q).add (n 1)).mono (by decide)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
