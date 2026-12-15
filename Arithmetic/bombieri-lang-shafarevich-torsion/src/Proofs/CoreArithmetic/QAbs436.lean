import Proofs.CoreArithmetic.PolynomialRingsNs1172ContainsSpecialLinear
set_option autoImplicit false

namespace PolynomialRingsNs1172.Q
def absDef_436 (k x : ℕ) : ℕ := x ^ 2 ^ k
def ContainsSpecialLinear (R : ℕ) : Prop := 65536 ≤ R
theorem artin_galois_eq_lem_8892 (k x : ℕ) : absDef_436 (k + 1) x = absDef_436 k x * absDef_436 k x := by rw [absDef_436, absDef_436, pow_succ, pow_mul, sq]
theorem abs_le_lem_1250 (a b x : ℕ) : absDef_436 a (absDef_436 b x) = absDef_436 (a + b) x := by rw [absDef_436, absDef_436, absDef_436, ← pow_mul, ← pow_add, add_comm]
theorem core_arithmetic_le_lem_1846 {a b : ℕ} (h : a ≤ b) (x : ℕ) : absDef_436 a x ≤ absDef_436 b x :=
  monotone_nat_of_le_succ (f := fun k => absDef_436 k x) (fun k => (Nat.le_mul_self _).trans_eq (artin_galois_eq_lem_8892 k x).symm) h
theorem core_arithmetic_le_lem_5336 (k x : ℕ) : x ≤ absDef_436 k x := Nat.le_self_pow (by positivity) x
theorem abs_le_lem_1406 (k : ℕ) {x y : ℕ} (h : x ≤ y) : absDef_436 k x ≤ absDef_436 k y := Nat.pow_le_pow_left h _
theorem ContainsSpecialLinear.mono {R R' : ℕ} (h : ContainsSpecialLinear R) (h' : R ≤ R') : ContainsSpecialLinear R' := le_trans h h'
theorem ContainsSpecialLinear.absDef_436 {R : ℕ} (h : ContainsSpecialLinear R) (j : ℕ) : ContainsSpecialLinear (absDef_436 j R) := h.mono (core_arithmetic_le_lem_5336 j R)
def Le (j R a : ℕ) : Prop := ContainsSpecialLinear R → a ≤ absDef_436 j R
namespace Le
variable {j R a b : ℕ}
theorem coreArithmeticDef_56 (h : a ≤ R) : Le j R a := fun _ => h.trans (core_arithmetic_le_lem_5336 j R)
theorem abelian_heights_le_lem_14 (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (core_arithmetic_le_lem_5336 j R)
theorem core_arithmetic_eq_lem_126 (h : a ≤ 65536) : Le j R a := abelian_heights_le_lem_14 h
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans_eq (artin_galois_eq_lem_8892 j R).symm
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR =>
  ((add_le_add (ha hR) (hb hR)).trans_eq (two_mul _).symm).trans
    ((Nat.mul_le_mul_right _ (le_trans (by norm_num) (hR.absDef_436 j))).trans_eq (artin_galois_eq_lem_8892 j R).symm)
theorem cont_measurable_norm_eq_lem (ha : Le j R a) : Le (j + 1) R (a ^ 2) := _root_.sq a ▸ ha.mul ha
theorem pow (i : ℕ) (ha : Le j R a) (hb : b ≤ 2 ^ i) : Le (j + i) R (a ^ b) := fun hR => (Nat.pow_le_pow_left (ha hR) b).trans
  ((Nat.pow_le_pow_right (le_trans (by norm_num) (hR.absDef_436 j)) hb).trans_eq ((abs_le_lem_1250 i j R).trans (by rw [add_comm])))
end Le
def T (k x : ℕ) : ℕ := absDef_436 k (x + 65536)
theorem core_arithmetic_le_lem_6122 (k x : ℕ) : ContainsSpecialLinear (T k x) := (Nat.le_add_left _ _).trans (core_arithmetic_le_lem_5336 k _)
theorem core_arithmetic_le_lem_3080 (k x : ℕ) : x ≤ T k x := (Nat.le_add_right _ _).trans (core_arithmetic_le_lem_5336 k _)
theorem core_arithmetic_le_lem_3260 {j k x y : ℕ} (h : j ≤ k) (h' : x ≤ y) : T j x ≤ T k y :=
  (core_arithmetic_le_lem_1846 h _).trans (abs_le_lem_1406 _ (Nat.add_le_add_right h' _))
theorem core_arithmetic_le_lem_1264 {a j k x y : ℕ} (h : a ≤ T j x) (hjk : j ≤ k := by omega) (hxy : x ≤ y := by omega) : a ≤ T k y :=
  h.trans (core_arithmetic_le_lem_3260 hjk hxy)
theorem core_arithmetic_le_lem_5026 {a x : ℕ} (k : ℕ) (h : a ≤ x := by omega) : a ≤ T k x := h.trans (core_arithmetic_le_lem_3080 k x)
theorem tensorLiouvilleDef_134 {a n x : ℕ} (j k : ℕ) (h : Le j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  core_arithmetic_le_lem_1264 ((h (core_arithmetic_le_lem_6122 k x)).trans_eq (abs_le_lem_1250 j k _)) hn le_rfl
theorem core_arithmetic_le_lem_6424 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x :=
  (abs_le_lem_1406 j (tensorLiouvilleDef_134 1 k (Le.add (j := 0) (.coreArithmeticDef_56 h) .abelian_heights_le_lem_14) le_rfl)).trans_eq ((abs_le_lem_1250 _ _ _).trans (by rw [T]; congr 1; omega))
theorem core_arithmetic_le_lem_1384 {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 h) hn le_rfl
theorem core_arithmetic_eq_lem_12598 (k x : ℕ) : 2 ^ k ≤ T k x := (Nat.lt_pow_self (by omega)).le
theorem toT {a k x : ℕ} (h : a ≤ T k x) : a ≤ PolynomialRingsNs1172.T k x := h.trans (by
  clear h
  induction k with
  | zero => exact (pow_one _).le
  | succ k ih => exact ((artin_galois_eq_lem_8892 _ _).trans_le (Nat.mul_le_mul ih ih)).trans (PolynomialRingsNs1172.sqrt_norm_sum_le_lem (PolynomialRingsNs1172.core_arithmetic_le_lem_6122 k x)))
theorem core_arithmetic_le_lem_3014 {k x n : ℕ} (h : k + x + 4 ≤ n) : T k x ≤ 2 ^ 2 ^ n := by
  have a : ∀ y i, y + 2 ^ i ≤ 2 ^ (y + i) := fun y i => by
    rw [pow_add]; nlinarith [Nat.lt_two_pow_self (n := y), Nat.one_le_two_pow (n := i)]
  refine (Nat.pow_le_pow_left ((a x 16).trans (Nat.pow_le_pow_right two_pos (a x 4))) _).trans ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
theorem core_arithmetic_le_lem_30 {a k x n : ℕ} (h : a ≤ T k x) (core_arithmetic_le_lem_5742 : 2 ≤ x) (hn : k + 5 ≤ n := by omega) : a ≤ x ^ 2 ^ n := by
  have b : 2 ^ 31 ≤ x ^ 31 := Nat.pow_le_pow_left core_arithmetic_le_lem_5742 31
  refine h.trans ((Nat.pow_le_pow_left (show x + 65536 ≤ x ^ 2 ^ 5 by rw [show 2 ^ 5 = 31 + 1 from rfl, pow_succ]; nlinarith) _).trans ?_)
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right two_pos (by omega))

end PolynomialRingsNs1172.Q
