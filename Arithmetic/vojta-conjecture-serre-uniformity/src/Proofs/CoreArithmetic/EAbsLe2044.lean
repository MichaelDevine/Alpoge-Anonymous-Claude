import Proofs.CoreArithmetic.AbcStatementTower
import Proofs.CoreArithmetic.EConstantZero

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

theorem core_arithmetic_eq_lem_10482 : Below h y 30 (blockSize k) := by
  have n := @core_arithmetic_eq_lem_1576 h y hy
  have linear_recurrence_eq_lem_486 := hk.add (n 1)
  have linear_recurrence_eq_lem_500 := hk.add (n 2)
  exact (((n 32).mul (linear_recurrence_eq_lem_486.pow 2)).mul (((((n 128).mul (linear_recurrence_eq_lem_500.pow 2)).mul (linear_recurrence_eq_lem_500.pow 5)).add ((n 16).mul (linear_recurrence_eq_lem_500.pow 5))).add
    ((n 16).mul (linear_recurrence_eq_lem_486.pow 3)))).mono (by decide)

theorem core_arithmetic_eq_lem_22984 : Below (h + 1) y 80 (ConstantFamily.comparisonConstantDiagonal k) := by
  have n₀ := @core_arithmetic_eq_lem_1576 h y hy
  have n := @core_arithmetic_eq_lem_1576 (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).core_arithmetic_eq_lem_310 b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).core_arithmetic_eq_lem_310 ((n₀ 25).add b₀)).mul (E.core_arithmetic_eq_lem_310 (b₀.add (n₀ 2)))).core_arithmetic_eq_lem_310 ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.core_arithmetic_eq_lem_310 ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem core_arithmetic_eq_lem_22810 : Below (h + 3) y 100 (constantM ConstantFamily.comparisonConstantDiagonal auxiliaryConstant k) := by
  have n := @core_arithmetic_eq_lem_1576 (h + 1) y hy
  have D := (core_arithmetic_eq_lem_22984 (le_add_right hy) ((core_arithmetic_eq_lem_1576 hy 20).mul (hk.pow 4)).core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem core_arithmetic_eq_lem_11924 : Below (h + 6) y 130 (constantZero k) := by
  have n := @core_arithmetic_eq_lem_1576 (h + 6) y hy
  have S : Below (h + 3) y 12 (ConstantTuple.constantSizeC (1000 * k ^ 8)) :=
    (((core_arithmetic_eq_lem_1576 hy 1000).mul (hk.pow 8)).add (core_arithmetic_eq_lem_1576 hy 4)).exp.exp.exp.mono (by decide)
  have M := (core_arithmetic_eq_lem_22810 (le_add_right hy) S.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem abs_le_lem_1944 (S N : ℕ) : CoreArithmeticNs156.coreArithmeticDef_220 S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [CoreArithmeticNs156.coreArithmeticDef_220]
  | succ S ih =>
    rw [CoreArithmeticNs156.coreArithmeticDef_220, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [CoreArithmeticNs156.mvpolyPolyDef_420, CoreArithmeticNs156.coreArithmeticDef_220]
    nlinarith

theorem core_arithmetic_eq_lem_8944 (d t : ℕ) : Below 7 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t) 300 (PolynomialRingsNs498 d t) := by
  have e : idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t = 100 * matrixLinearDef_1332 d t := by rw [idealNormIdealDiscrDef_2, matrixLinearDef_1332, CoreArithmeticNs156.core_arithmetic_eq_lem_9880]; ring
  have h1 := core_arithmetic_le_lem_4364 d t
  have h2 := core_arithmetic_le_lem_3250 d t
  rw [PolynomialRingsNs498, polynomialRingsDef_700, polynomialRingsDef_1122, coreArithmeticDef_1432]
  generalize idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t = l at e ⊢
  generalize matrixLinearDef_1332 d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @core_arithmetic_eq_lem_1576 0 l hy
  have n := @core_arithmetic_eq_lem_1576 1 l hy
  have L : Below 0 l 0 l := core_arithmetic_le_lem_2822 Nat.lt_two_pow_self.le
  have R : Below 0 l 0 r := L.core_arithmetic_le_lem_78 (by omega)
  have D : Below 0 l 0 d := L.core_arithmetic_le_lem_78 (by omega)
  have m0 : 2 * CoreArithmeticNs156.coreArithmeticDef_260 l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [CoreArithmeticNs156.coreArithmeticDef_260, CoreArithmeticNs156.coreArithmeticDef_2210, CoreArithmeticNs156.coreArithmeticDef_2754, pow_succ]
    omega
  have M : Below 0 l 8 (CoreArithmeticNs156.coreArithmeticDef_260 l) := core_arithmetic_le_lem_2822 (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : Below 0 l 8 (2 ^ (2 * CoreArithmeticNs156.coreArithmeticDef_260 l)) := Nat.pow_le_pow_right two_pos m0
  have κ : Below 1 l 30 (CoreArithmeticNs156.coreArithmeticDef_2392 l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (CoreArithmeticNs156.coreArithmeticDef_2748 + 2) (by decide))))).add (n₀ 1)).up.core_arithmetic_eq_lem_310 S).core_arithmetic_le_lem_78 (abs_le_lem_1944 _ _)).mono
      (by decide)
  have K : Below 1 l 40 (polynomial_rings_eq_lem_3802 d r CoreArithmeticNs156.coreArithmeticDef_32 l (CoreArithmeticNs156.coreArithmeticDef_260 l) (CoreArithmeticNs156.coreArithmeticDef_2392 l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ CoreArithmeticNs156.coreArithmeticDef_32 (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).core_arithmetic_eq_lem_310 (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (core_arithmetic_eq_lem_10482 (le_add_right hy) K.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  have B := (core_arithmetic_eq_lem_11924 (le_add_right hy) O.core_arithmetic_prop_lem_1400).core_arithmetic_le_lem_3624
  have C : Below 0 l 20 (r * F.wittSubspaceDef_370 d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @core_arithmetic_eq_lem_1576 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem core_arithmetic_le_lem_190 (d t : ℕ) : idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 d t = 8800 * (2 ^ d * (t + 2)) := by rw [idealNormIdealDiscrDef_2, CoreArithmeticNs156.core_arithmetic_eq_lem_9880]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end CoreArithmeticNs3956
open CoreArithmeticNs3956

theorem core_arithmetic_le_lem_2826 (d n : ℕ) : PolynomialRingsNs498 d n ≤ tower 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (core_arithmetic_eq_lem_8944 d n) (core_arithmetic_le_lem_5722 9 ((Nat.add_le_add_left (by decide) _).trans (core_arithmetic_le_lem_190 d n)))

theorem core_arithmetic_le_lem_754 (n : ℕ) : CoreArithmeticNs98 n ≤ tower 10 (2 ^ 15 * (n + 2)) := by
  have h3 : Below 8 (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 1 n) 2 3 := core_arithmetic_le_lem_2822 (by rw [pow_add]; have := Nat.two_pow_pos (idealNormIdealDiscrDef_2 CoreArithmeticNs156.coreArithmeticDef_32 1 n); omega)
  exact le_trans ((h3.core_arithmetic_eq_lem_310 (core_arithmetic_eq_lem_8944 1 n)).mono (c' := 302) (by decide)) (core_arithmetic_le_lem_5722 10 (core_arithmetic_le_lem_190 1 n))

theorem core_arithmetic_eq_lem_14568 (h : ∀ d n : ℕ, ArtinGaloisNs1958 d (1 / (n + 1)) (PolynomialRingsNs498 d n)) : IsCoreArithmeticEqPred1212 := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_2826 d n)) (zero_le_one.trans (discr_abs_le_lem_18 F))))

theorem core_arithmetic_eq_lem_1816 (h : ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (CoreArithmeticNs98 n)) : IsCoreArithmeticEqPred1682 := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (core_arithmetic_le_lem_754 n)) (by positivity))

end Arithmetic2.E
