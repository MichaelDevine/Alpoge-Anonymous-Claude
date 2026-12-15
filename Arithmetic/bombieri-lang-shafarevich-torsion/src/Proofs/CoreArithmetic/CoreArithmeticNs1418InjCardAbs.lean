import Proofs.AbelianHeights.CoreArithmeticNs1418ContainsSpecialLinear

set_option autoImplicit false
namespace CoreArithmeticNs1418

theorem inj_card_abs_le_lem (k x : ℕ) : absDef_436 k x = MatrixLinearNs2726.absDef_436 k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [absDef_436, MatrixLinearNs2726.absDef_436, ih]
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
theorem core_arithmetic_eq_lem_20330 (k R : ℕ) : E (k + 1) R = absDef_436 (E k R) (E k R) := rfl
theorem core_arithmetic_eq_lem_9652 (R : ℕ) : E 0 R = R := rfl
theorem abs_le_lem_1444 (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [core_arithmetic_eq_lem_20330, ih, Nat.add_right_comm, core_arithmetic_eq_lem_20330]
theorem core_arithmetic_le_lem_5820 {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => core_arithmetic_le_lem_5336 _ _) h
theorem core_arithmetic_le_lem_4468 (k R : ℕ) : R ≤ E k R := core_arithmetic_le_lem_5820 (Nat.zero_le k) R
theorem matrix_linear_le_lem_1746 (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (core_arithmetic_le_lem_1846 ih _).trans (abs_le_lem_1406 _ ih)
theorem ContainsSpecialLinear.mono {R R' : ℕ} (h : ContainsSpecialLinear R) (h' : R ≤ R') : ContainsSpecialLinear R' := le_trans h h'
theorem ContainsSpecialLinear.E {R : ℕ} (h : ContainsSpecialLinear R) (k : ℕ) : ContainsSpecialLinear (E k R) := h.mono (core_arithmetic_le_lem_4468 k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (core_arithmetic_le_lem_5820 hjk R)
theorem core_arithmetic_le_lem_5026 {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (core_arithmetic_le_lem_4468 k R)
theorem core_arithmetic_le_lem_6560 {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (core_arithmetic_le_lem_5820 hjk R))
theorem core_arithmetic_le_lem_154 {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (core_arithmetic_le_lem_4468 k R))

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
theorem matrix_linear_eq_lem_192 {k R a : ℕ} (hR : ContainsSpecialLinear R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (core_arithmetic_le_lem_1846 (le_trans (by norm_num) (hR.E k)) _)
theorem matrix_linear_prop_of_surj_lem_4 {R a : ℕ} (hR : ContainsSpecialLinear R) (h : Le 99 R a) : a ≤ E 1 R := matrix_linear_eq_lem_192 (k := 0) hR h
theorem abs_le_lem_10 {R n : ℕ} (hR : ContainsSpecialLinear R) (hn : n ≤ R) : absDef_436 (99 * n) R ≤ E 2 R :=
  (core_arithmetic_le_lem_1846 (matrix_linear_prop_of_surj_lem_4 hR ((Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 hn) : Le 1 R _).mono)) R).trans (abs_le_lem_1406 _ (core_arithmetic_le_lem_4468 1 R))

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
theorem core_arithmetic_le_lem_968 {k R : ℕ} {x : ℝ} (hR : ContainsSpecialLinear R) (h : CoreArithmeticNs580 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (matrix_linear_eq_lem_192 hR h2))

example {R a b : ℕ} (hR : ContainsSpecialLinear R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := core_arithmetic_le_lem_5026 4 ha
  have hb : b ≤ E 4 R := up hb
  refine matrix_linear_eq_lem_192 hR ?_
  repeat' first | exact Le.coreArithmeticDef_56 ha | exact Le.coreArithmeticDef_56 hb | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178

theorem CoreArithmeticNs3170.matrix_linear_mem_of_mvpoly_poly_lem_134 {g M b : ℕ} (h : CoreArithmeticNs3170 g M b) : ContainsSpecialLinear b :=
  le_trans (le_trans (show 65536 ≤ absDef_436 2 4 from le_rfl) ((abs_le_lem_1406 2 (by omega)).trans (core_arithmetic_le_lem_1846 (by norm_num) _)))
    (h.low.trans h.le.1)
theorem CoreArithmeticNs3170.core_arithmetic_le_lem_1050 {g M b : ℕ} (h : CoreArithmeticNs3170 g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((core_arithmetic_le_lem_5336 3 _).trans (h.low.trans h.le.1))
theorem CoreArithmeticNs3170.nat_deg_exists_lem_2 {g M b : ℕ} (h : CoreArithmeticNs3170 g M b) : 0 < M := h.polynomial_rings_prop_lem_952.1

end CoreArithmeticNs1418
