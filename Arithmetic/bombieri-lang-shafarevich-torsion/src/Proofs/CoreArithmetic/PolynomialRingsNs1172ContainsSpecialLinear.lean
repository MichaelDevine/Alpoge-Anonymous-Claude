import Proofs.PolynomialRings.PolynomialRingsNs1172Abs436
set_option autoImplicit false

namespace PolynomialRingsNs1172
def ContainsSpecialLinear (R : ℕ) : Prop := 65536 ≤ R
theorem artin_galois_eq_lem_8892 (k x : ℕ) : absDef_436 (k + 1) x = 2 ^ absDef_436 k x := rfl
theorem abs_le_lem_1250 (a b x : ℕ) : absDef_436 a (absDef_436 b x) = absDef_436 (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [artin_galois_eq_lem_8892, ih, Nat.add_right_comm, artin_galois_eq_lem_8892]
theorem core_arithmetic_le_lem_1846 {a b : ℕ} (h : a ≤ b) (x : ℕ) : absDef_436 a x ≤ absDef_436 b x :=
  monotone_nat_of_le_succ (f := fun k => absDef_436 k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem core_arithmetic_le_lem_5336 (k x : ℕ) : x ≤ absDef_436 k x := core_arithmetic_le_lem_1846 (Nat.zero_le k) x
theorem abs_le_lem_1406 (k : ℕ) {x y : ℕ} (h : x ≤ y) : absDef_436 k x ≤ absDef_436 k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem ContainsSpecialLinear.mono {R ArtinGaloisNs2232 : ℕ} (h : ContainsSpecialLinear R) (h2 : R ≤ ArtinGaloisNs2232) : ContainsSpecialLinear ArtinGaloisNs2232 := le_trans h h2
def Le (j R a : ℕ) : Prop := ContainsSpecialLinear R → a ≤ absDef_436 j R
theorem sqrt_norm_sum_le_lem {x : ℕ} (h : ContainsSpecialLinear x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem ContainsSpecialLinear.absDef_436 {R : ℕ} (h : ContainsSpecialLinear R) (j : ℕ) : ContainsSpecialLinear (absDef_436 j R) := h.mono (core_arithmetic_le_lem_5336 j R)
namespace Le
variable {j R a b : ℕ}
theorem coreArithmeticDef_56 (h : a ≤ R) : Le j R a := fun _ => h.trans (core_arithmetic_le_lem_5336 j R)
theorem abelian_heights_le_lem_14 (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (core_arithmetic_le_lem_5336 j R)
theorem core_arithmetic_eq_lem_126 (h : a ≤ 65536) : Le j R a := abelian_heights_le_lem_14 h
theorem core_arithmetic_le_lem_78 (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (core_arithmetic_le_lem_1846 hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (sqrt_norm_sum_le_lem (hR.absDef_436 j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := sqrt_norm_sum_le_lem (hR.absDef_436 j); have h4 : 65536 ≤ absDef_436 j R := hR.absDef_436 j
  rw [artin_galois_eq_lem_8892]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ absDef_436 j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (absDef_436 j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ absDef_436 (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (sqrt_norm_sum_le_lem (hR.absDef_436 j)))
theorem core_arithmetic_eq_lem_178 (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).core_arithmetic_le_lem_78 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem core_arithmetic_prop_lem_12 (ha : Le j R a) : Le j R (a - b) := ha.core_arithmetic_le_lem_78 (Nat.sub_le _ _)
theorem core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (sqrt_norm_sum_le_lem (hR.absDef_436 j)))
end Le
def CoreArithmeticNs580 (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace CoreArithmeticNs580
variable {j R b : ℕ} {x y : ℝ}
theorem coreArithmeticDef_56 (h0 : 0 ≤ x) (h : x ≤ R) : CoreArithmeticNs580 j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.coreArithmeticDef_56 le_rfl⟩
theorem abelian_heights_le_lem_14 (h : |x| ≤ 65536 := by norm_num) : CoreArithmeticNs580 j R x := ⟨65536, by exact_mod_cast h, Le.abelian_heights_le_lem_14⟩
theorem matrix_det_eq_lem_2 (h : Le j R b) : CoreArithmeticNs580 j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem core_arithmetic_le_lem_78 (h : |x| ≤ |y|) (hy : CoreArithmeticNs580 j R y) : CoreArithmeticNs580 j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : CoreArithmeticNs580 j R x) (hjk : j ≤ k := by norm_num) : CoreArithmeticNs580 k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : CoreArithmeticNs580 j R x) (hy : CoreArithmeticNs580 j R y) : CoreArithmeticNs580 (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : CoreArithmeticNs580 j R x) (hy : CoreArithmeticNs580 j R y) : CoreArithmeticNs580 (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : CoreArithmeticNs580 j R x) (hb : Le j R b) : CoreArithmeticNs580 (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : CoreArithmeticNs580 j R x) (hy : CoreArithmeticNs580 j R y) : CoreArithmeticNs580 j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem exp_abs_eq_lem (hx : CoreArithmeticNs580 j R x) : CoreArithmeticNs580 j R |x| := hx.core_arithmetic_le_lem_78 (abs_abs x).le
theorem exp (hx : CoreArithmeticNs580 j R x) : CoreArithmeticNs580 (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.abelian_heights_le_lem_14 h2⟩
theorem primePrimeDef_2 (hx : CoreArithmeticNs580 j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.core_arithmetic_le_lem_78 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end CoreArithmeticNs580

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
theorem core_arithmetic_le_lem_968 {a : ℝ} {n x : ℕ} (j k : ℕ) (h : CoreArithmeticNs580 j (T k x) a) (hn : j + k ≤ n := by omega) : a ≤ T n x :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self a).trans h1).trans (Nat.cast_le.2 (tensorLiouvilleDef_134 j k h2 hn))
theorem Le.T {j R a : ℕ} (k : ℕ) (h : Le j R a) : Le (k + (j + 1)) R (T k a) := fun hR =>
  (abs_le_lem_1406 k ((h.add Le.abelian_heights_le_lem_14) hR)).trans_eq (abs_le_lem_1250 _ _ _)
theorem core_arithmetic_le_lem_6424 {j k x y : ℕ} (h : y ≤ T k x) : T j y ≤ T (j + k + 1) x := tensorLiouvilleDef_134 (j + (0 + 1)) k ((Le.coreArithmeticDef_56 h).T j)
theorem abs_le_lem_1466 (j n x : ℕ) : (T j)^[n] x ≤ T ((j + 1) * n) x := by
  induction n with
  | zero => exact core_arithmetic_le_lem_3080 _ _
  | succ n ih => rw [Function.iterate_succ_apply']; exact core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 ih) (le_of_eq (by ring))
theorem abs_le_lem_1774 (k x : ℕ) : x + k ≤ absDef_436 k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt Nat.lt_two_pow_self)
theorem core_arithmetic_le_lem_5216 (k x : ℕ) : T k x ≤ absDef_436 (k + x + 4) 1 := by
  rw [← abs_le_lem_1250, ← abs_le_lem_1250, T, add_comm]
  exact abs_le_lem_1406 _ (abs_le_lem_1774 x _)

example {x a b : ℕ} (ha : a ≤ x) (hb : b ≤ T 3 x) : (a + 2) ^ b * b.factorial + 7 ≤ T 20 x := by
  have ha := core_arithmetic_le_lem_5026 3 ha
  refine tensorLiouvilleDef_134 9 3 ?_
  repeat' first | exact Le.coreArithmeticDef_56 (by with_reducible assumption) | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178

end PolynomialRingsNs1172
