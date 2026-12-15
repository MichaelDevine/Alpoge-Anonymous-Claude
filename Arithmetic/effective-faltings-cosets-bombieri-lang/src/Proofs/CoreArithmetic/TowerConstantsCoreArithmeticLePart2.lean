import Proofs.PolynomialRings.TowerConstantsCardLePred94
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticLe

namespace Arithmetic2.TowerConstants
open E WittSubspaceNs70 E.CoreArithmeticNs3956

theorem core_arithmetic_le_lem_5862 (n : ℕ) : coreArithmeticDef_1440 2000 n ≤ 2 ^ (12 * n + 48) := by
  have hP : n < 2 ^ n := Nat.lt_two_pow_self
  have hQ : 1755 ^ n ≤ 2 ^ (11 * n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hPQ : 2 ^ n ≤ 2 ^ (11 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have hP1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have e : 2 ^ (12 * n + 48) = 2 ^ 48 * (2 ^ n * 2 ^ (11 * n)) := by ring
  have hm : max (max n 10) 2000 ≤ n + 2000 := by omega
  have hB : combinatoricsGraphDef_180 2000 n ≤ 2023 * 2 ^ (11 * n) := by unfold combinatoricsGraphDef_180 coreArithmeticDef_1512; omega
  have hC : coreArithmeticDef_1114 2000 n ≤ combinatoricsGraphDef_180 2000 n * coreArithmeticDef_1054 n + (100 * n + 610) := by unfold coreArithmeticDef_1114; omega
  unfold coreArithmeticDef_1440
  rw [e]
  have hc : coreArithmeticDef_1054 n = 1729 * 2 ^ n := rfl
  rw [hc] at hC ⊢
  generalize combinatoricsGraphDef_180 2000 n = B at *
  generalize 2 ^ n = P at *
  generalize 2 ^ (11 * n) = Q at *
  nlinarith

variable {y : ℕ} (hy : 20 ≤ y)
include hy

theorem core_arithmetic_le_lem_1852 {a : ℕ} (ha : a ≤ 2 ^ y) : Below 0 y 6 (200 * coreArithmeticDef_1440 2000 a ^ 2) := by
  have h1 : 200 * coreArithmeticDef_1440 2000 a ^ 2 ≤ 2 ^ (24 * a + 104) := by
    calc 200 * coreArithmeticDef_1440 2000 a ^ 2 ≤ 2 ^ 8 * (2 ^ (12 * a + 48)) ^ 2 := 
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (core_arithmetic_le_lem_5862 a) 2)
      _ = 2 ^ (24 * a + 104) := by ring
  have h_le_hyp_11598 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
  have h2 : 24 * a + 104 ≤ 2 ^ (y + 6) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem core_arithmetic_le_lem_5540 {a : ℕ} (ha : a ^ 2 ≤ 2 ^ y) : Below 0 y 3 (3 ^ (a ^ 2 + a + 8)) := by
  have h1 : 3 ^ (a ^ 2 + a + 8) ≤ 2 ^ (2 * (a ^ 2 + a + 8)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h_le_hyp_11598 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
  have e : 2 ^ (y + 3) = 8 * 2 ^ y := by ring
  have prop_fld_1970 : a ≤ a ^ 2 := by nlinarith
  have h2 : 2 * (a ^ 2 + a + 8) ≤ 2 ^ (y + 3) := by omega
  exact h1.trans (Nat.pow_le_pow_right two_pos h2)

theorem core_arithmetic_prop_lem_3784 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : Below 1 y 0 k) :
    Below 1 y 6 (coreArithmeticDef_2322 a k) := by
  have n := @core_arithmetic_eq_lem_1576 1 y hy
  unfold coreArithmeticDef_2322
  exact ((((n 2).mul hk).add (n 2)).core_arithmetic_eq_lem_310 (core_arithmetic_le_lem_5540 hy ha)).mono (c' := 6) (by decide)

theorem core_arithmetic_prop_lem_3454 {a K : ℕ} (ha : a ≤ 2 ^ y) (hK : Below 1 y 0 K) : Below 1 y 80 (ConstantFamily.comparisonConstant (a ^ 2) a K) := by
  have n₀ := @core_arithmetic_eq_lem_1576 0 y hy
  have n := @core_arithmetic_eq_lem_1576 1 y hy
  have A : Below 0 y 0 a := core_arithmetic_le_lem_2822 ha
  have b₀ := A.pow 2
  have b := b₀.up
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).core_arithmetic_eq_lem_310 b₀)).mul hK).add (n 1)))).mono (c' := 20) (by decide)
  have Ab := (((n 4).mul A.up).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).core_arithmetic_eq_lem_310 ((n₀ 25).add b₀)).mul (E.core_arithmetic_eq_lem_310 (b₀.add (n₀ 2)))).core_arithmetic_eq_lem_310 ((n₀ 8).mul (A.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul A.up).mul H).mul b).mul (E.pow 3)).mul (Ab.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul A.up).mul (E.pow 3)).mul Ab).mul (Y.core_arithmetic_eq_lem_310 ((n₀ 2).mul b₀))).add (n 100)).mono
    (by decide)

theorem core_arithmetic_eq_lem_6948 {a m : ℕ} (ha : a ≤ 2 ^ y) (hm : Below 1 y 0 m) : Below 1 y 8 (CoreArithmeticNs3364.IsExpLePred30 a m) := by
  have n := @core_arithmetic_eq_lem_1576 1 y hy
  unfold CoreArithmeticNs3364.IsExpLePred30
  exact (((n 100).mul (hm.pow 3)).core_arithmetic_eq_lem_310 (core_arithmetic_le_lem_1852 hy ha)).mono (c' := 8) (by decide)

theorem core_arithmetic_eq_lem_16852 {a k : ℕ} (ha : a ≤ 2 ^ y) (hk : Below 1 y 0 k) : Below 1 y 96 (CoreArithmeticNs3364.polynomialRingsDef_366 a k) := by
  have n := @core_arithmetic_eq_lem_1576 1 y hy
  have K := ((n 20).mul (hk.pow 4)).mono (c' := 6) (by decide)
  have D := (core_arithmetic_prop_lem_3454 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 6)))
    K.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  have m := (((n 2).mul hk).mul D).mono (c' := 88) (by decide)
  have P := (core_arithmetic_eq_lem_6948 (le_add_right hy) (ha.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right y 88)))
    m.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  unfold CoreArithmeticNs3364.polynomialRingsDef_366
  exact P.mono (by decide)

theorem core_arithmetic_prop_lem_3936 {a k : ℕ} (ha : a ^ 2 ≤ 2 ^ y) (hk : Below 1 y 0 k) :
    Below 1 y 106 (coreArithmeticDef_868 CoreArithmeticNs3364.polynomialRingsDef_366 a k) := by
  have n := @core_arithmetic_eq_lem_1576 1 y hy
  have T := core_arithmetic_prop_lem_3784 hy ha hk
  have h5 : 5 * a ^ 2 ≤ 2 ^ (y + 6) := by
    have e : 2 ^ (y + 6) = 64 * 2 ^ y := by ring
    omega
  have M := (core_arithmetic_eq_lem_16852 (le_add_right hy) h5 T.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  unfold coreArithmeticDef_868
  exact ((M.add (n 1)).mul T).mono (by decide)

theorem core_arithmetic_prop_lem_450 {a k : ℕ} (ha : a ^ 4 ≤ 2 ^ y) (hk : Below 1 y 0 k) : Below 1 y 122 (coreArithmeticDef_2280 a k) := by
  have n := @core_arithmetic_eq_lem_1576 1 y hy
  have K := ((n 1000).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have core_arithmetic_eq_lem_23628 : (6 * a ^ 2) ^ 2 ≤ 2 ^ (y + 10) := by
    have e : (6 * a ^ 2) ^ 2 = 36 * (a ^ 2 * a ^ 2) := by ring
    have matrix_linear_eq_lem_662 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
    have h_le_hyp_11598 : 2 ^ 20 ≤ 2 ^ y := Nat.pow_le_pow_right two_pos hy
    have e' : 2 ^ (y + 10) = 1024 * 2 ^ y := by ring
    rw [e, e']
    rw [matrix_linear_eq_lem_662] at ha
    linarith
  have L := (core_arithmetic_prop_lem_3936 (le_add_right hy) core_arithmetic_eq_lem_23628 K.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  have A := ((n (10 ^ 4)).mul (hk.pow 8)).mono (c' := 10) (by decide)
  have B := ((A.mul (L.add (n 1))).pow 2).mono (c' := 122) (by decide)
  exact B

omit hy in
theorem core_arithmetic_prop_lem_2096 (h : IsCoreArithmeticLePred328) : CoreArithmeticNs3956 := by
  intro d t
  obtain ⟨-, hs, -, IsConvexMeasureExistsPred82⟩ := h d t
  obtain ⟨y, mvpolyPolyMvpolyDef_202⟩ : ∃ y, y = 4 * idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 32 := ⟨_, rfl⟩
  have el : idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t = 8800 * (2 ^ d * (t + 2)) := by rw [idealNormIdealDiscrDef_2, CoreArithmeticNs156.core_arithmetic_eq_lem_9880]; ring
  have coreArithmeticDef_1504 : matrixLinearDef_1332 d t = 88 * (2 ^ d * (t + 2)) := by rw [matrixLinearDef_1332]; ring
  have hP : 2 ^ d ≤ 2 ^ d * (t + 2) := Nat.le_mul_of_pos_right _ (by omega)
  have hdP : d < 2 ^ d := Nat.lt_two_pow_self
  have hy : 20 ≤ y := by omega
  have h_step_hyp_21018 : 2 ^ (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 11) ≤ 2 ^ y := Nat.pow_le_pow_right two_pos (by omega)
  have hll : idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t < 2 ^ (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 11) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have h_le_hyp_1842 : combinatoricsGraphDef d t ^ 4 ≤ 2 ^ y := by
    calc combinatoricsGraphDef d t ^ 4 ≤ (2 ^ (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 8)) ^ 4 := Nat.pow_le_pow_left hs 4
      _ = 2 ^ (4 * idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 32) := by ring
      _ = 2 ^ y := by rw [mvpolyPolyMvpolyDef_202]
  have h_dvd_hyp_98 : 8 * combinatoricsGraphDef d t ≤ 2 ^ y := by
    have e : 2 ^ (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 11) = 8 * 2 ^ (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 8) := by ring
    omega
  have Z : Below 1 y 0 (size d t) :=
    IsConvexMeasureExistsPred82.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h_dvd_hyp_98))
  have B := core_arithmetic_prop_lem_450 hy h_le_hyp_1842 Z
  have R : Below 0 y 0 (matrixLinearDef_1332 d t) := core_arithmetic_le_lem_2822 (by rw [Nat.add_zero]; omega)
  have D : Below 0 y 0 d := core_arithmetic_le_lem_2822 (by rw [Nat.add_zero]; omega)
  have n₀ := @core_arithmetic_eq_lem_1576 0 y hy
  have one := @core_arithmetic_eq_lem_1576 1 y hy 1
  have C : Below 0 y 20 (matrixLinearDef_1332 d t * F.wittSubspaceDef_370 d (matrixLinearDef_1332 d t)) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono
      (by decide)
  have X : coreArithmeticDef_1928 d t + 1 ≤ AbcStatement.tower 3 (y + 132) :=
    ((((C.up.add B).add ((B.add one).mul Z)).add one).add one).mono (c' := 132) (by decide)
  have matrix_linear_eq_lem_8308 : 10 ^ 5 * 2 ^ d * (t + 2) = 100000 * (2 ^ d * (t + 2)) := by ring
  calc coreArithmeticDef_1928 d t < coreArithmeticDef_1928 d t + 1 := Nat.lt_succ_self _
    _ ≤ AbcStatement.tower 3 (y + 132) := X
    _ ≤ AbcStatement.tower 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1) := core_arithmetic_le_lem_5722 3 (by rw [matrix_linear_eq_lem_8308]; omega)

end Arithmetic2.TowerConstants
