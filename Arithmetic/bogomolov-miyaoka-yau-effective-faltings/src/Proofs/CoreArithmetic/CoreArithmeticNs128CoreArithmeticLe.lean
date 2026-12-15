import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmetic1198
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticLe

namespace Arithmetic2.CoreArithmeticNs128
open E WittSubspaceNs70 E.CoreArithmeticNs3956 PolynomialRingsNs1992
open TowerConstants (core_arithmetic_le_lem_1408)

theorem core_arithmetic_le_lem_4556 {y c y' a : ℕ} (h : Below 0 y c a) (le : y + c ≤ y') : Below 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem core_arithmetic_le_lem_5468 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : Below 0 y 0 a :=
  core_arithmetic_le_lem_2822 (h.trans (Nat.pow_le_pow_right two_pos le))

theorem core_arithmetic_prop_lem_3454 {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : Below 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : Below 0 y 0 K) : Below 0 (y + 3 * i + 100) 0 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n := @core_arithmetic_eq_lem_1576 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : Below 0 y 0 (a ^ 2) := core_arithmetic_le_lem_5468 ha hi
  have A : Below 0 y 0 a := b.core_arithmetic_le_lem_78 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := core_arithmetic_le_lem_1408
    (((core_arithmetic_le_lem_1408 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (core_arithmetic_le_lem_1408 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, Below 0 y c z → c ≤ 30 → Below 0 (y + 2 * i + 30) 0 z := fun h hc => core_arithmetic_le_lem_4556 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (core_arithmetic_le_lem_4556 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20) (by decide)
  have Z := core_arithmetic_le_lem_1408 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact core_arithmetic_le_lem_4556 ((((core_arithmetic_le_lem_4556 X (show _ ≤ y + 3 * i + 60 by omega)).mul (core_arithmetic_le_lem_4556 Z (by omega))).add
    (core_arithmetic_le_lem_4556 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

theorem core_arithmetic_le_lem_4316 {j a : ℕ} (ha : a ≤ 2 ^ j) : 200 * CoreArithmeticNs4020.coreArithmeticDef_2832 a ≤ 2 ^ (j * 3 + 32) := by
  have one : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  rw [pow_add, pow_mul]
  generalize 2 ^ j = P at ha one
  have h₁ : P ≤ P * P := Nat.le_mul_self P
  have h₂ : P * P ≤ P * P * P := Nat.le_mul_of_pos_right _ one
  have hl : CoreArithmeticNs4020.coreArithmeticDef_2600 a ≤ 4096 * (P * P) := by
    have : (108 * a + 72) * (a + 1) ≤ 360 * (P * P) :=
      (Nat.mul_le_mul (show _ ≤ 180 * P by omega) (show _ ≤ 2 * P by omega)).trans_eq (by ring)
    unfold CoreArithmeticNs4020.coreArithmeticDef_2600 coreArithmeticDef_1512
    omega
  have hh : CoreArithmeticNs4020.coreArithmeticDef_2600 a * CoreArithmeticNs4020.coreArithmeticDef_388 a ≤ 4194304 * (P * P * P) :=
    (Nat.mul_le_mul hl (show _ ≤ 1024 * P by unfold CoreArithmeticNs4020.coreArithmeticDef_388; omega)).trans_eq (by ring)
  rw [CoreArithmeticNs4020.coreArithmeticDef_2832, show P ^ 3 = P * P * P by ring]
  omega

theorem core_arithmetic_prop_lem_3062 {y j u a k : ℕ} (hy : 20 ≤ y) (ha : a ≤ 2 ^ j) (hu : 2 * j + 1 ≤ 2 ^ u) (hj : u + 2 * j ≤ y)
    (hk : Below 0 y 0 k) : Below 0 (y + 10 * j + 200) 0 (coreArithmeticDef_2104 a k) := by
  have n := @core_arithmetic_eq_lem_1576 0 y hy
  have matrix_linear_eq_lem_2406 : a ^ 2 ≤ 2 ^ (2 * j) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left ha 2
  have h2 : Below 0 u 0 (2 * a ^ 2) :=
    le_trans (show 2 * a ^ 2 ≤ 2 ^ (2 * j + 1) by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos hu)
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := core_arithmetic_prop_lem_3454 (y := y + 6) (by omega) matrix_linear_eq_lem_2406 (by omega) (core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 h2 matrix_linear_eq_lem_2406) (by omega))
    K.core_arithmetic_prop_lem_1400
  have m := ((core_arithmetic_le_lem_4556 (((n 2).mul hk).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((core_arithmetic_le_lem_4556 (n 100) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  exact core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408 Q (core_arithmetic_le_lem_4316 ha)) (by omega)

theorem core_arithmetic_prop_lem_450 {x a k : ℕ} (hx : 20 ≤ x) (ha : a ≤ 2 ^ x) (hk : Below 0 (2 * x + 100) 0 k) :
    Below 0 (50 * x + 500) 0 (coreArithmeticDef_2280 a k) := by
  have n := @core_arithmetic_eq_lem_1576 0 (2 * x + 100) (by omega)
  have sq : ∀ {b i : ℕ}, b ≤ 2 ^ i → 6 * b ^ 2 + 1 ≤ 2 ^ (2 * i + 3) := fun {b i} h => by
    have h₁ : b ^ 2 ≤ 2 ^ (2 * i) := by rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left h 2
    have h₂ : 1 ≤ 2 ^ (2 * i) := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have a₁ := sq ha
  have a₂ : 5 * (6 * a ^ 2) ^ 2 ≤ 2 ^ (2 * (2 * x + 3) + 3) := le_trans (by omega) (sq (Nat.le_of_succ_le a₁))
  have e : 20 * (6 * a ^ 2 + 1) ^ 4 ≤ 2 ^ (5 + (2 * x + 3) * 4) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
  have hu : 2 * (2 * (2 * x + 3) + 3) + 1 ≤ 2 ^ (x + 4) := by
    have : x < 2 ^ x := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have T : Below 0 (10 * x + 140) 0 (coreArithmeticDef_2322 (6 * a ^ 2) (1000 * k ^ 8)) :=
    core_arithmetic_le_lem_4556 (core_arithmetic_le_lem_1408
      ((((n 2).mul ((n 1000).mul (hk.pow 8))).add (n 2)).mono (c' := 14) (by decide)) e) (by omega)
  have M := core_arithmetic_le_lem_4556 (core_arithmetic_prop_lem_3062 (by omega) a₂ hu (by omega) T) (show _ ≤ 50 * x + 450 by omega)
  have one := @core_arithmetic_eq_lem_1576 0 (50 * x + 450) (by omega) 1
  have A := core_arithmetic_le_lem_4556 (((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)) (show _ ≤ 50 * x + 450 by omega)
  exact core_arithmetic_le_lem_4556 (((A.mul (((M.add one).mul (core_arithmetic_le_lem_4556 T (by omega))).add one)).pow 2).mono (c' := 20) (by decide))
    (by omega)

theorem core_arithmetic_prop_lem_76 {d r l x : ℕ} (hx : 20 ≤ x) (hl : l ≤ x) (hr : r ≤ l) (hd : d ≤ l) (hm : CoreArithmeticNs156.coreArithmeticDef_260 l + 1 ≤ 2 ^ x) :
    Below 0 (2 * x + 100) 0 (blockSize (polynomial_rings_eq_lem_3802 d r CoreArithmeticNs156.coreArithmeticDef_32 l (CoreArithmeticNs156.coreArithmeticDef_260 l) (mvpolyPolyDef_960 l))) := by
  have small : ∀ {a : ℕ}, a ≤ x → Below 0 x 0 a := fun h => core_arithmetic_le_lem_2822 (h.trans Nat.lt_two_pow_self.le)
  have n := @core_arithmetic_eq_lem_1576 0 x hx
  have M : Below 0 x 0 (CoreArithmeticNs156.coreArithmeticDef_260 l + 1) := core_arithmetic_le_lem_2822 hm
  have log_sum_prod_exists_lem : 2 * CoreArithmeticNs156.coreArithmeticDef_260 l ≤ 2 ^ (x + 1) := by rw [pow_add]; omega
  have T := (n 8).mul (M.pow 2)
  have N := ((n 2).mul (T.mul ((small hl).add (n (CoreArithmeticNs156.coreArithmeticDef_2748 + 2) (by decide))))).mono (c' := 10) (by decide)
  have up : ∀ {c z : ℕ}, Below 0 x c z → c ≤ 20 → Below 0 (x + (x + 1)) 0 z := fun h hc => core_arithmetic_le_lem_4556 h (by omega)
  have fac : Below 0 (x + (x + 1)) 1 (2 * CoreArithmeticNs156.coreArithmeticDef_260 l).factorial :=
    (core_arithmetic_le_lem_1408 (core_arithmetic_le_lem_2822 log_sum_prod_exists_lem) log_sum_prod_exists_lem).core_arithmetic_le_lem_78 (Nat.factorial_le_pow _)
  have κ : Below 0 (x + (x + 1)) 20 (mvpolyPolyDef_960 l + 1) :=
    ((((up ((((n 2).mul M).add (n 2)).mul N) (by decide)).mul fac).mul (core_arithmetic_le_lem_1408 (N.add (n 1)) log_sum_prod_exists_lem)).add
      (up (n 1) (by decide))).mono (by decide)
  have P : Below 0 (x + (x + 1)) 2 ((8 * d) ^ (d + 1)) :=
    core_arithmetic_le_lem_1408 ((n 8).mul (small (hd.trans hl)))
      ((show d + 1 ≤ x + 1 by omega).trans Nat.lt_two_pow_self.le)
  have K : Below 0 (x + (x + 1)) 40 (polynomial_rings_eq_lem_3802 d r CoreArithmeticNs156.coreArithmeticDef_32 l (CoreArithmeticNs156.coreArithmeticDef_260 l) (mvpolyPolyDef_960 l)) :=
    ((up (((n 100).mul (small (hd.trans hl))).mul ((small (hr.trans hl)).pow 4)) (by decide)).mul
      ((up (T.mul (((small hl).add (n CoreArithmeticNs156.coreArithmeticDef_32 (by decide))).add (n 1))) (by decide)).add (P.mul κ))).mono (by decide)
  exact core_arithmetic_le_lem_4556 (core_arithmetic_eq_lem_10482 (by omega) K.core_arithmetic_prop_lem_1400) (by omega)

theorem core_arithmetic_eq_lem_20278 : CoreArithmeticNs128.CoreArithmeticNs3956 := by
  intro d t
  have hs := (TowerConstants.core_arithmetic_eq_lem_648 d t).2.1
  have el : idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t = 8800 * (2 ^ d * (t + 2)) := by rw [idealNormIdealDiscrDef_2, CoreArithmeticNs156.core_arithmetic_eq_lem_9880]; ring
  have coreArithmeticDef_1504 : matrixLinearDef_1332 d t = 88 * (2 ^ d * (t + 2)) := by rw [matrixLinearDef_1332]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  obtain ⟨x, ex⟩ : ∃ x, x = idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 8 := ⟨_, rfl⟩
  rw [← ex] at hs
  have Z : Below 0 (2 * x + 100) 0 (size d t) :=
    core_arithmetic_prop_lem_76 (by omega) (by omega) (by omega) (by omega) ((le_max_right _ _).trans hs)
  have B := core_arithmetic_prop_lem_450 (by omega) hs Z
  have small : ∀ {a : ℕ}, a ≤ x → Below 0 (50 * x + 500) 0 a := fun h =>
    core_arithmetic_le_lem_5468 (h.trans Nat.lt_two_pow_self.le) (by omega)
  have R := small (a := matrixLinearDef_1332 d t) (by omega)
  have D := small (a := d) (by omega)
  have n := @core_arithmetic_eq_lem_1576 0 (50 * x + 500) (by omega)
  have C : Below 0 (50 * x + 500) 20 (matrixLinearDef_1332 d t * F.wittSubspaceDef_370 d (matrixLinearDef_1332 d t)) :=
    (R.mul ((n 100).mul (((n 100).mul ((D.add (n 1)).pow 3)).add ((D.add (n 1)).mul (R.pow 4))))).mono (by decide)
  have X : coreArithmeticDef_922 coreArithmeticDef_2280 d t + 1 ≤ AbcStatement.tower 2 (50 * x + 500 + 30) :=
    ((((C.add B).add ((B.add (n 1)).mul (core_arithmetic_le_lem_4556 Z (by omega)))).add (n 1)).add (n 1)).mono (c' := 30) (by decide)
  have matrix_linear_eq_lem_8308 : 5 * 10 ^ 5 * 2 ^ d * (t + 2) = 500000 * (2 ^ d * (t + 2)) := by ring
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (X.trans (core_arithmetic_le_lem_5722 2 (by rw [matrix_linear_eq_lem_8308]; omega)))

end Arithmetic2.CoreArithmeticNs128
